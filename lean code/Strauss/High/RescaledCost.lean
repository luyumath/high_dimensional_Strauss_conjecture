module

public import Strauss.High.PatchRescale
public import Strauss.High.WeightedCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise scaling of both terms with a weight. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

theorem rescaled_power_lower (hp : 1 < p) (hΩ : 0 < Ω) {v w : ℝ} (hv : 0 ≤ v)
    (hw : Ω/2 ≤ w) :
    weightAmplitude p Ω / 2 * v^p ≤ w * (weightAmplitude p Ω * v)^p := by
  let A := weightAmplitude p Ω
  have hA : 0 < A := Real.rpow_pos_of_pos hΩ _
  calc
    _ = Ω/2 * (A*v)^p := by
      rw [Real.mul_rpow hA.le hv, ← mul_assoc, div_mul_eq_mul_div Ω, (weightAmplitude_powers hp hΩ).1]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (by positivity)

theorem rescaled_cost_upper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hp : 1 < p) (hΩ : 0 < Ω) {v w : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (hw' : w ≤ Ω)
    (g : X) (R : ℝ) :
    let A := weightAmplitude p Ω
    weightedCost p hp w R (A*v) (A • g) ≤ A * cost p hp R v g := by
  intro A
  have hA : 0 < A := Real.rpow_pos_of_pos hΩ _
  have hr : 0 ≤ 1/(p+1) := by
    have := zero_lt_one.trans hp
    positivity
  have h₁ : w * (A*v)^p ≤ A * v^p := by
    refine (mul_le_mul_of_nonneg_right hw' (by positivity : 0 ≤ (A*v)^p)).trans_eq ?_
    rw [Real.mul_rpow hA.le hv, ← mul_assoc, (weightAmplitude_powers hp hΩ).1]
  have h₂ : w^(1/(p+1)) * ‖A • g‖^(q p hp) ≤ A * ‖g‖^(q p hp) := by
    refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hw hw' hr)
      (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hA, Real.mul_rpow hA.le (norm_nonneg g),
      ← mul_assoc, (weightAmplitude_powers hp hΩ).2]
  unfold weightedCost cost
  rw [mul_add A, mul_add A, ← mul_div_assoc]
  exact add_le_add (add_le_add h₁ h₂) le_rfl

end Strauss.High.Grid
end
