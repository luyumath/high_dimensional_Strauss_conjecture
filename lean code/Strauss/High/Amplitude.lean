module

public import Strauss.High.PatchConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The amplitude is fixed before the scale λ is chosen. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

theorem choose_amplitude (hn : 11 ≤ n) (hp : 1 < p) :
    ∃ b : ℝ, 0 < b ∧ (2 : ℝ)^p * patchCoeff p * b^(p-1) ≤ ((n : ℝ)-1)/2 := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have ha : 0 < ((n : ℝ)-1)/2 := by linarith
  have hk := patchCoeff_pos hp
  have hd : 0 < (2 : ℝ)^p * patchCoeff p := by positivity
  have h := div_pos ha hd
  refine ⟨(((n : ℝ)-1)/2 / ((2 : ℝ)^p * patchCoeff p)) ^ (p-1)⁻¹, Real.rpow_pos_of_pos h _, ?_⟩
  rw [Real.rpow_inv_rpow h.le (sub_pos.mpr hp).ne', mul_div_cancel₀ _ hd.ne']

theorem amplitude_power (hp : 1 < p) {b v u : ℝ} (hb : 0 < b)
    (hsmall : (2 : ℝ)^p * patchCoeff p * b^(p-1) ≤ ((n : ℝ)-1)/2)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hu : 0 ≤ u) :
    patchCoeff p * (2*b*v*u)^p ≤ b*v * (((n : ℝ)-1)/2 * u^p) := by
  have hk := patchCoeff_pos hp
  have hu' := Real.rpow_nonneg hu p
  have hb' : b^p = b^(p-1)*b := by
    rw [← Real.rpow_add_one hb.ne', sub_add_cancel]
  calc
    _ = (2 : ℝ)^p * patchCoeff p * b^(p-1) * (b*v^p*u^p) := by
      rw [Real.mul_rpow (by positivity) hu, Real.mul_rpow (by positivity) hv,
        Real.mul_rpow (by positivity) hb.le, hb']
      ring
    _ ≤ (2 : ℝ)^p * patchCoeff p * b^(p-1) * (b*v*u^p) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one hv hv' hp.le) hb.le) hu')
        (by positivity)
    _ ≤ ((n : ℝ)-1)/2 * (b*v*u^p) := mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = _ := by ring

end Strauss.High.Grid
end
