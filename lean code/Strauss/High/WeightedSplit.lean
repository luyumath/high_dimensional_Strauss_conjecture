module

public import Strauss.High.WeightedPositivePatch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remaining linear and second-time-derivative terms in a single cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {V : Type*} [NormedAddCommGroup V] {μ : ℝ}

theorem weighted_split_cost (hp : 1 < p) {W : Space n → ℝ} (hW : ∀ x, 0 ≤ W x) (hl : 0 < L) (hr : 0 < R)
    {a d : Space n → ℝ} {g : Space n → V}
    (ha : ∀ x, 0 ≤ a x) (hai : Integrable a) (hdi : Integrable d)
    (hi : Integrable (fun x => weightedCost p hp (W x) R (a x) (g x)))
    (hu : (∫ x, weightedCost p hp (W x) R (a x) (g x) + L^2/R^2 * |d x|) ≤ C * μ) :
    (∫ x, weightedCost p hp (W x) R (a x) (g x)) ≤ C * μ ∧ (∫ x, a x) ≤ C * μ * R^2 ∧
      (∫ x, |d x|) ≤ C * μ * (R^2/L^2) := by
  have h₁ (x) : a x / R^2 ≤ weightedCost p hp (W x) R (a x) (g x) :=
    le_add_of_nonneg_left (add_nonneg (mul_nonneg (hW x) (Real.rpow_nonneg (ha x) _))
      (mul_nonneg (Real.rpow_nonneg (hW x) _) (Real.rpow_nonneg (norm_nonneg _) _)))
  have h₂ : 0 ≤ ∫ x, weightedCost p hp (W x) R (a x) (g x) :=
    integral_nonneg fun x => (div_nonneg (ha x) (sq_nonneg R)).trans (h₁ x)
  have h₃ : 0 ≤ L^2/R^2 * ∫ x, |d x| :=
    mul_nonneg (by positivity) (integral_nonneg fun x => abs_nonneg _)
  rw [integral_add hi (hdi.abs.const_mul _), integral_const_mul] at hu
  have hcost := (le_add_of_nonneg_right h₃).trans hu
  have hint := (integral_mono (hai.div_const (R^2)) hi h₁).trans hcost
  rw [integral_div] at hint
  have htime := (le_add_of_nonneg_left h₂).trans hu
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hr)] at htime
  refine ⟨hcost,(div_le_iff₀ (sq_pos_of_pos hr)).mp hint,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos hl),mul_comm]
  exact htime

end Strauss.High.Grid
end
