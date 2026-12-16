module

public import Strauss.High.TimeLoss
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison with both nonlinear terms in the open spatial ball, before applying the spatial cutoff. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p A B b R M v u z : ℝ}

theorem patch_dominance (hp : 1 < p) (hR : 0 < R)
    (hB : 2*A + 2*patchCoeff p ≤ 2*((n : ℝ)-4)*B)
    (hb : 0 < b) (hsmall : (2 : ℝ)^p * patchCoeff p * b^(p-1) ≤ ((n : ℝ)-1)/2)
    (hm : 0 ≤ M) (hM : M^(p-1)*R^2 ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hu : 0 ≤ u) (hz : 0 ≤ z) (hzu : z ≤ 2*u) :
    patchCoeff p * ((b*v*z)^p + M^(p-1) * (b*v*z)) ≤
      b*v * (((n : ℝ)-1)/2 * u^p + (2*(n-4)*B-2*A)/R^2 * u) := by
  have hk := patchCoeff_pos hp
  have hu' : b*v*z ≤ 2*b*v*u := by
    rw [show 2*b*v*u = b*v*(2*u) by ring]
    exact mul_le_mul_of_nonneg_left hzu (by positivity)
  calc
    _ ≤ patchCoeff p * ((2*b*v*u)^p + M^(p-1) * (2*b*v*u)) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (Real.rpow_le_rpow (by positivity) hu' (zero_lt_one.trans hp).le)
        (mul_le_mul_of_nonneg_left hu' (by positivity))) hk.le
    _ ≤ _ := by
      rw [mul_add, mul_add (b*v)]
      apply add_le_add (amplitude_power hp hb hsmall hv hv' hu)
      calc
        _ = 2*patchCoeff p*M^(p-1) * (b*v*u) := by ring
        _ ≤ (2*((n : ℝ)-4)*B-2*A)/R^2 * (b*v*u) :=
          mul_le_mul_of_nonneg_right (coeff_M hR hp hB hM) (by positivity)
        _ = _ := by ring

end Strauss.High.Grid
end
