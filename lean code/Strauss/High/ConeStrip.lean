module

public import Strauss.High.ExcessSupport
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on a finite time interval from the support of the solution. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem cone_derivative_outside
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → u (t,x) = 0)
    (v : ℝ × Space n) (ht : 0 ≤ t) (hx : t+b < ‖x‖) :
    forwardD v u (t,x) = 0 := by
  have ho : IsOpen {y : ℝ × Space n | y.1+b < ‖y.2‖} :=
    isOpen_lt (continuous_fst.add continuous_const) continuous_snd.norm
  have he : u =ᶠ[𝓝[forwardDomain n] (t,x)] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show (t,x) ∈ _ from hx)),
      self_mem_nhdsWithin] with y hy hz
    exact hs y.1 hz y.2 hy
  exact (forwardD_germ_zero v he).self_of_nhdsWithin ht

theorem cone_strip_bound (hc : ContinuousOn u (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → u (t,x) = 0) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x, |u (t,x)| ≤ C := by
  let K := Icc 0 T ×ˢ closedBall (0 : Space n) (T+b)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : K ⊆ forwardDomain n := fun _ h => h.1.1
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x
  by_cases hx : ‖x‖ ≤ T+b
  · rw [← Real.norm_eq_abs]
    exact (hC (t,x) ⟨ht,mem_closedBall_zero_iff.mpr hx⟩).trans (le_max_left _ _)
  rw [hs t ht.1 x ((add_le_add_left ht.2 b).trans_lt (lt_of_not_ge hx)), abs_zero]
  exact le_max_right _ _

theorem cone_derivative_bound (hc : ContDiffOn ℝ 1 u (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → u (t,x) = 0) (T : ℝ) (v : ℝ × Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x, |forwardD v u (t,x)| ≤ C :=
  cone_strip_bound (forwardD_continuous hc v)
    (b := b) (fun _ ht _ hx => cone_derivative_outside hs v ht hx) T

theorem cone_compact_decay (hc : ContinuousOn u (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → u (t,x) = 0)
    (htime : ∀ t > T, ∀ x, u (t,x) = 0) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ x, |u (t,x)| ≤ C*(1+t)^(-a) := by
  have hw : ContinuousOn (fun z : ℝ × Space n => (1+z.1)^a) (forwardDomain n) :=
    (continuousOn_const.add continuous_fst.continuousOn).rpow_const fun _ hz =>
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one hz).ne'
  obtain ⟨C,hC,h⟩ := cone_strip_bound (hc.mul hw) (b := b)
    (fun t ht x hx => by simp only [Pi.mul_apply, hs t ht x hx, zero_mul]) T
  refine ⟨C,hC,?_⟩
  intro t ht x
  have hpos : 0 < 1+t := by linarith
  by_cases hT : t ≤ T
  · have hm := h t ⟨ht,hT⟩ x
    rw [Real.rpow_neg hpos.le, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hpos a)]
    simpa only [Pi.mul_apply, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hpos a)] using hm
  rw [htime t (lt_of_not_ge hT), abs_zero]
  positivity

end Strauss.High.Grid
end
