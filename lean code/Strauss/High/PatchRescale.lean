module

public import Strauss.High.WeightAmplitude
public import Strauss.High.Reduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rescaled size conditions and pointwise inequality on a selected cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p L R M c C z σ δ r t A Ω : ℝ} {i : Index n}
variable {F K : Set (ℝ × Space n)} {E w W : ℝ × Space n → ℝ}
variable {u : SpacetimeTest n}

theorem patch_size_div (hp : 1 < p) (hA : 1 ≤ A) (hM : 0 ≤ M) (hz : 0 < z)
    (hR : 0 < R) (hs : M^(p-1)*R^2 ≤ 1) (hd : z * R^(alpha p hp + 2) ≤ δ) :
    0 ≤ M/A ∧ 0 < z/A ∧ (M/A)^(p-1)*R^2 ≤ 1 ∧ z/A * R^(alpha p hp + 2) ≤ δ := by
  have hA' := zero_lt_one.trans_le hA
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (div_le_self hM hA) (sub_nonneg.mpr hp.le)) (sq_nonneg R)).trans hs
  · exact (mul_le_mul_of_nonneg_right (div_le_self hz.le hA)
      (Real.rpow_nonneg hR.le _)).trans hd

theorem patch_linear_power (hp : 1 < p) (hΩ : 0 < Ω) (hM : 0 ≤ M) :
    (M / weightAmplitude p Ω)^(p-1) = M^(p-1) * Ω := by
  have hA : 0 < weightAmplitude p Ω := Real.rpow_pos_of_pos hΩ _
  rw [Real.div_rpow hM hA.le, div_eq_mul_inv, ← Real.rpow_neg hA.le, neg_sub,
    (weightAmplitude_cancel hp hΩ).2]

theorem patch_point_scale (hp : 1 < p) (hΩ : 0 < Ω) (hM : 0 ≤ M)
    {v w d : ℝ} (hv : 0 ≤ v) (hw : w ≤ Ω)
    (h : patchCoeff p * (v^p + (M / weightAmplitude p Ω)^(p-1)*v) -
      (z / weightAmplitude p Ω)/6 ≤ d) :
    let A := weightAmplitude p Ω
    patchCoeff p * w * ((A*v)^p + M^(p-1)*(A*v)) - z/6 ≤ A*d := by
  intro A
  have hA : 0 < A := Real.rpow_pos_of_pos hΩ _
  have hK : 0 ≤ patchCoeff p := mul_nonneg (by positivity) (zero_le_one.trans (coeffs hp).2.1)
  have he : Ω*(A*v)^p = A*v^p := by
    rw [Real.mul_rpow hA.le hv, ← mul_assoc, (weightAmplitude_powers hp hΩ).1]
  have hl : Ω*(M^(p-1)*(A*v)) = A*((M / A)^(p-1)*v) := by
    rw [patch_linear_power hp hΩ hM]
    ring
  have hz : A * (z / A / 6) = z / 6 := by
    rw [← mul_div_assoc, mul_div_cancel₀ _ hA.ne']
  calc
    _ ≤ patchCoeff p * Ω * ((A*v)^p + M^(p-1)*(A*v)) - z/6 :=
      sub_le_sub (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hK)
        (by positivity)) le_rfl
    _ = A * (patchCoeff p * (v^p + (M / A)^(p-1)*v) - (z/A)/6) := by
      rw [mul_assoc (patchCoeff p) Ω, mul_add Ω, he, hl, ← mul_add A, mul_sub A,
        hz, mul_left_comm (patchCoeff p) A]
    _ ≤ A*d := mul_le_mul_of_nonneg_left h hA.le

end Strauss.High.Grid
end
