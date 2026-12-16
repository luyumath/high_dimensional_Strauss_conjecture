module

public import Strauss.High.BarrierBounds
public import Strauss.High.Indices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact power comparison in Lemma 3.1, including both zero factors. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem cutoff_pow_split (hχ : 0 ≤ χ) (hp : 1 < p) :
    χ ^ p = χ * χ ^ (p-1) := by
  simpa only [show 1+(p-1)=p by ring, Real.rpow_one] using
    Real.rpow_add_of_nonneg hχ zero_le_one (sub_nonneg.mpr hp.le)

theorem time_pow_split (ht : 0 ≤ t) (hp : 1 < p) :
    (t^3) ^ p = t * (t^2) ^ ((3*p-1)/2) := by
  rw [← Real.rpow_natCast_mul ht, ← Real.rpow_natCast_mul ht,
    show ((3:ℕ):ℝ)*p = 1+((2:ℕ):ℝ)*((3*p-1)/2) by push_cast; ring,
    Real.rpow_add_of_nonneg ht zero_le_one (by push_cast; linarith), Real.rpow_one]

theorem shifted_pow_split (hd : 0 < d) (hp : 1 < p) :
    (d ^ (-(alpha p hp+3)/2)) ^ p =
      d ^ (-(alpha p hp+3)/2) / d ^ ((3*p-1)/2) := by
  rw [← Real.rpow_mul hd.le, ← Real.rpow_sub hd]
  apply congrArg (fun u : ℝ => d ^ u)
  linarith only [alpha_mul_p hp]

theorem barrierPhi_power_eq (hp : 1 < p) (hR : 0 < R) (b : ℝ)
    (hz : z ∈ forwardDomain n) :
    barrierPhi (alpha p hp) R b z ^ p =
      barrierPsi (alpha p hp) R b z * coneCut R b z ^ (p-1) *
        (z.1^2 / barrierQ R z) ^ ((3*p-1)/2) := by
  have hχ : 0 ≤ coneCut R b z := smoothCut_nonneg _ _ _
  have hd := barrierQ_pos hR hz
  have ht : 0 ≤ z.1 := hz
  unfold barrierPhi barrierPsi barrierF
  rw [Real.mul_rpow hχ (mul_nonneg (pow_nonneg ht _) (Real.rpow_nonneg hd.le _)),
    Real.mul_rpow (pow_nonneg ht _) (Real.rpow_nonneg hd.le _),
    cutoff_pow_split hχ hp, time_pow_split ht hp, shifted_pow_split hd hp,
    Real.div_rpow (sq_nonneg _) hd.le]
  ring

theorem barrierPhi_power_le (hp : 1 < p) (hb : 0 < b) (hbR : b < R)
    (hz : z ∈ forwardDomain n) :
    barrierPhi (alpha p hp) R b z ^ p ≤ barrierPsi (alpha p hp) R b z := by
  have ha : 0 < alpha p hp := div_pos (by norm_num) (sub_pos.mpr hp)
  have hR := hb.trans hbR
  have hd := barrierQ_pos hR hz
  have hχ : 0 ≤ coneCut R b z := smoothCut_nonneg _ _ _
  have hχ' : coneCut R b z ≤ 1 := smoothCut_le_one (neg_lt_neg hbR) _
  have hΨ := (barrierPsi_bounds ha hb hbR hz).1
  rw [barrierPhi_power_eq hp hR b hz]
  exact (mul_le_of_le_one_right (mul_nonneg hΨ (Real.rpow_nonneg hχ _))
    (Real.rpow_le_one (div_nonneg (sq_nonneg _) hd.le)
      ((div_le_one hd).mpr (time_sq_le_barrierQ hR hz)) (by linarith))).trans
      (mul_le_of_le_one_right hΨ (Real.rpow_le_one hχ hχ' (sub_nonneg.mpr hp.le)))

end Strauss.High.Grid
end
