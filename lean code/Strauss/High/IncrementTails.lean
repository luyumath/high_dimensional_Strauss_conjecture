module

public import Strauss.High.IncrementRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform control of the two tails on a bounded time interval. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {ρ d : ℝ} {J N : ℕ}

theorem root_ratio_pow (hρ : 0 ≤ ρ) (d : ℝ) (j : ℕ) :
    ρ ^ ((j : ℝ) / d) = (ρ ^ d⁻¹)^j := by
  rw [div_eq_mul_inv, mul_comm, Real.rpow_mul_natCast hρ]

theorem geometric_root_tail (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d) (J N : ℕ) :
    (∑ j ∈ Finset.Ico J N, ρ ^ ((j : ℝ) / d)) ≤ ρ ^ ((J : ℝ) / d) / (1 - ρ ^ d⁻¹) := by
  simp only [root_ratio_pow hρ]
  exact geom_sum_Ico_le_of_lt_one (Real.rpow_nonneg hρ _)
    (Real.rpow_lt_one hρ hρ' (inv_pos.mpr hd))

theorem geometric_root_tail_zero (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d) :
    Tendsto (fun J : ℕ => ρ ^ ((J : ℝ) / d) / (1 - ρ ^ d⁻¹)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hρ _)
    (Real.rpow_lt_one hρ hρ' (inv_pos.mpr hd))
  simpa only [root_ratio_pow hρ, zero_div] using h.div_const (1 - ρ ^ d⁻¹)

theorem partial_tail_bound {V : Type*} [NormedAddCommGroup V] {A : ℝ}
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (hd : 0 < d)
    (f : ℕ → V) (hf : ∀ j : ℕ, ‖f j‖ ≤ A * ρ ^ ((j : ℝ) / d)) (hJN : J ≤ N) :
    ‖(∑ j ∈ Finset.range N, f j) - ∑ j ∈ Finset.range J, f j‖ ≤
      A * (ρ ^ ((J : ℝ) / d) / (1 - ρ ^ d⁻¹)) := by
  rw [← Finset.sum_Ico_eq_sub f hJN]
  refine (norm_sum_le _ f).trans ((Finset.sum_le_sum fun j _ => hf j).trans ?_)
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (geometric_root_tail hρ hρ' hd J N) hA

theorem CorrectionSequence.increment_tails
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : 0 ≤ t) (htT : t ≤ T) (hJN : J ≤ N) :
    let A := (3 : ℝ)^p * C * maxMass (total (excess p w₀))
    let a := 1 - cOne p c / 4
    let u := fun j => compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)
    let v := fun j => compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))
    ‖(∑ j ∈ Finset.range N, u j) - ∑ j ∈ Finset.range J, u j‖ ≤
      A^p⁻¹ * Real.exp (T / p) * (a ^ ((J : ℝ) / p) / (1 - a ^ p⁻¹)) ∧
    ‖(∑ j ∈ Finset.range N, v j) - ∑ j ∈ Finset.range J, v j‖ ≤
      A^(q p hp)⁻¹ * Real.exp (T / q p hp) *
        (a ^ ((J : ℝ) / q p hp) / (1 - a ^ (q p hp)⁻¹)) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p hp)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds hp).1.le⟩
  intro A a u v
  have hA : 0 ≤ A := mul_nonneg (by positivity) (s.initial.mass_nonneg hp)
  have ha : 0 ≤ a := sub_nonneg.mpr hθ'.le
  have ha' : a < 1 := sub_lt_self _ hθ
  have h := s.root_bounds hσ hC hθ' le_rfl ht htT
  exact ⟨partial_tail_bound (by positivity) ha ha' (zero_lt_one.trans hp) u
    (fun j => (h j).1) hJN,
    partial_tail_bound (by positivity) ha ha' (zero_lt_one.trans (q_bounds hp).1) v
      (fun j => (h j).2) hJN⟩

end Strauss.High.Grid
end
