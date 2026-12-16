module

public import Strauss.High.PatchJet
public import Strauss.High.Reuse.PowerBall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The localized L¹ bound by polar coordinates. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l A ρ ν : ℝ}

theorem polar_second (n : ℕ) (hρ : 0 < ρ) :
    let g := (Metric.ball (0 : Space n) ρ).indicator (fun x => ‖x‖ ^ (2-(n : ℝ)))
    Integrable g ∧ (∫ x, g x) =
      (n : ℝ) * volume.real (Metric.ball (0 : Space n) 1) * (ρ^2/2) := by
  intro g
  have hn : -(Module.finrank ℝ (Space n) : ℝ) < 2-(n : ℝ) := by
    simp only [Space, finrank_euclideanSpace_fin]
    linarith
  refine ⟨(integrable_indicator_iff measurableSet_ball).mpr (integrableOn_norm_rpow_ball hn), ?_⟩
  dsimp only [g]
  rw [integral_indicator measurableSet_ball, integral_norm_rpow_ball hn hρ.le]
  simp only [Space, finrank_euclideanSpace_fin,
    show (n : ℝ)+(2-(n : ℝ)) = 2 by ring, Real.rpow_two]

theorem linear_integral (hn : 11 ≤ n) (hA : 0 < A) (hl : 0 < l) (hρ : 0 < ρ)
    (z : Space n) (f : Space n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hu : ∀ x, f x ≤ A*l^ν*regRadius l (x-z)^(2-(n : ℝ)))
    (hz : ∀ x, ρ ≤ ‖x-z‖ → f x = 0) :
    (∫ x, f x) ≤ A*l^ν*((n : ℝ) * volume.real (Metric.ball (0 : Space n) 1) * (ρ^2/2)) := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let g := (Metric.ball (0 : Space n) ρ).indicator (fun x => ‖x‖ ^ (2-(n : ℝ)))
  obtain ⟨hi,hg⟩ := polar_second n hρ
  have hc : ∀ᵐ x ∂volume, f x ≤ A*l^ν*g (x-z) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) z)] with x hx
    dsimp only [g]
    have hm : x-z ∈ Metric.ball 0 ρ ↔ ‖x-z‖ < ρ := by rw [Metric.mem_ball, dist_zero_right]
    by_cases h : ‖x-z‖ < ρ
    · rw [indicator_of_mem (hm.mpr h)]
      have hr : 0 < ‖x-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
      exact (hu x).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr (regRadius_ge hl (x-z)).2 (by linarith)) (by positivity))
    · rw [indicator_of_notMem (mt hm.mp h), hz x (le_of_not_gt h), mul_zero]
  calc
    _ ≤ ∫ x, A*l^ν*g (x-z) := integral_mono_of_nonneg (Eventually.of_forall hf)
      ((hi.comp_sub_right z).const_mul _) hc
    _ = _ := by rw [integral_const_mul, integral_sub_right_eq_self g z, hg]

end Strauss.High.Grid
end
