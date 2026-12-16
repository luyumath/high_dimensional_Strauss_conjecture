module

public import Strauss.High.Amplitude
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second, linear term in (spikelap) controls the time cutoff and the term involving M. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {L R A v z u d B p M : ℝ} {n : ℕ}

theorem time_loss (hR : 0 < R) (hRL : R ≤ L) (hA : 0 < A)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hzu : z ≤ 2*u)
    (hd : -A/L^2 * v ≤ d) :
    -(2*A)/R^2 * (v*u) ≤ d*z := by
  have h := div_le_div_of_nonneg_left hA.le (sq_pos_of_pos hR)
    (pow_le_pow_left₀ hR.le hRL 2)
  have hd' : -A/R^2 * v ≤ d := by
    rw [neg_div] at hd ⊢
    exact (mul_le_mul_of_nonneg_right (neg_le_neg h) hv).trans hd
  calc
    _ = -A/R^2 * v * (2*u) := by ring
    _ ≤ -A/R^2 * v * z := mul_le_mul_of_nonpos_left hzu
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hA.le) (sq_nonneg _)) hv)
    _ ≤ d*z := mul_le_mul_of_nonneg_right hd' hz

theorem spatial_gain (hR : 0 < R) (hRL : R ≤ L) (hA : 0 < A)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hzu : z ≤ 2*u)
    (hd : -A/L^2 * v ≤ d) {D : ℝ}
    (hD : ((n : ℝ)-1)/2 * u ^ p + 2*(n-4)*B/R^2 * u ≤ D) :
    v * (((n : ℝ)-1)/2 * u ^ p + (2*(n-4)*B-2*A)/R^2 * u) ≤ d*z + v*D := by
  have ht := time_loss hR hRL hA hv hz hzu hd
  rw [sub_div (2*((n : ℝ)-4)*B) (2*A)]
  rw [neg_div] at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hD hv]

theorem coeff_M (hR : 0 < R) (hp : 1 < p)
    (hB : 2*A + 2*patchCoeff p ≤ 2*((n : ℝ)-4)*B)
    (hM : M^(p-1)*R^2 ≤ 1) :
    2 * patchCoeff p * M^(p-1) ≤ (2*((n : ℝ)-4)*B-2*A)/R^2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hR), mul_assoc (2 * patchCoeff p)]
  have hk := patchCoeff_pos hp
  exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 2*patchCoeff p)).trans
    (by linarith only [hB])

end Strauss.High.Grid
end
