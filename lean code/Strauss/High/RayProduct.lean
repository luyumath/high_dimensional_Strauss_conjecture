module

public import Strauss.High.AbsorbFrequency
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform Leibniz estimate on the fixed radial interval. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}
variable {a b : ℝ → ℂ}


theorem product_deriv_le (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hj : j ≤ k)
    (hu : ∀ i ≤ k, ‖iteratedDeriv i a ρ‖ ≤ A)
    (hv : ∀ i ≤ k, ‖iteratedDeriv i b ρ‖ ≤ B) :
    ‖iteratedDeriv j (fun r => a r * b r) ρ‖ ≤ 2^k * A * B := by
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_mul_le ha hb ρ (n := j) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ) * A * B := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i (by omega)) (by positivity))
        (hv (j-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hA) hB

theorem interval_jet_bound (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j ≤ k, ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a ρ‖ ≤ A := by
  have hb (j : ℕ) := (isCompact_Icc (a := (1/2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (PaleyWiener.contDiff_top_iteratedDeriv ha j).continuous.continuousOn
  induction k with
  | zero =>
    obtain ⟨B, hB⟩ := hb 0
    refine ⟨max 0 B, le_max_left _ _, ?_⟩
    intro j hj ρ hρ
    rw [show j = 0 by omega]
    exact (hB ρ hρ).trans (le_max_right _ _)
  | succ k ih =>
    obtain ⟨A, hA, ha'⟩ := ih
    obtain ⟨B, hB⟩ := hb (k+1)
    refine ⟨max A B, le_max_of_le_left hA, ?_⟩
    intro j hj ρ hρ
    rcases Nat.eq_or_lt_of_le hj with rfl | h
    · exact (hB ρ hρ).trans (le_max_right _ _)
    · exact (ha' j (by omega) ρ hρ).trans (le_max_left _ _)

end Strauss.High.Grid
end
