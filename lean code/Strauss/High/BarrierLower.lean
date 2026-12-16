module

public import Strauss.High.BarrierBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two lower bounds in the cone of propagation. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrierQ_upper (hR : 0 < R) (hbR : b < R) (hz : z ∈ forwardDomain n)
    (hx : ‖z.2‖ ≤ z.1+b) :
    barrierQ R z ≤ 2*(1+R)^2*(1+z.1)^2 := by
  have ht : 0 ≤ z.1 := hz
  have hs : 1+z.1+R ≤ (1+R)*(1+z.1) := by linarith [mul_nonneg hR.le ht]
  have hr : ‖z.2‖ ≤ 1+z.1+R := by linarith
  unfold barrierQ
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hr 2,
    pow_le_pow_left₀ ((norm_nonneg _).trans hr) hs 2]

theorem barrierF_lower (ha : 0 < a) (hR : 0 < R) (hbR : b < R) (hz : z ∈ forwardDomain n)
    (hx : ‖z.2‖ ≤ z.1+b) :
    (2*(1+R)^2)^(-(a+3)/2) * (1+z.1)^(-a-3) ≤ barrierF a R z := by
  have h := Real.rpow_le_rpow_of_nonpos (barrierQ_pos hR hz)
    (barrierQ_upper hR hbR hz hx) (show -(a+3)/2 ≤ 0 by linarith)
  rwa [Real.mul_rpow (by positivity) (sq_nonneg _),
      barrier_sq_power a (add_nonneg zero_le_one hz)] at h

theorem barrierPsi_lower (ha : 0 < a) (hR : 0 < R) (hbR : b < R)
    (hz : z ∈ forwardDomain n) (hx : ‖z.2‖ ≤ z.1+b) :
    (2*(1+R)^2)^(-(a+3)/2) * z.1 * (1+z.1)^(-a-3) ≤ barrierPsi a R b z := by
  rw [barrierPsi, coneCut_one hbR hx, one_mul, mul_comm _ z.1, mul_assoc]
  exact mul_le_mul_of_nonneg_left (barrierF_lower ha hR hbR hz hx) hz

theorem barrier_time_lower (ha : 0 < a) (ht : 1 ≤ t) :
    (2:ℝ)^(-a-3) * t^(-a) ≤ t^3 * (1+t)^(-a-3) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have he : t^3 * t^(-a-3) = t^(-a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ht']
    congr 1
    push_cast
    ring
  calc
    _ = t^3 * (2*t)^(-a-3) := by
      rw [Real.mul_rpow (by norm_num) ht'.le, mul_left_comm, he]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
      (pow_nonneg ht'.le _)

theorem barrierPhi_lower (ha : 0 < a) (hR : 0 < R) (hbR : b < R)
    (ht : 1 ≤ z.1) (hx : ‖z.2‖ ≤ z.1+b) :
    (2*(1+R)^2)^(-(a+3)/2) * (2:ℝ)^(-a-3) * z.1^(-a) ≤ barrierPhi a R b z := by
  have hz : z ∈ forwardDomain n := zero_le_one.trans ht
  calc
    _ ≤ (2*(1+R)^2)^(-(a+3)/2) * (z.1^3 * (1+z.1)^(-a-3)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (barrier_time_lower ha ht) (by positivity)
    _ = z.1^2 * ((2*(1+R)^2)^(-(a+3)/2) * z.1 * (1+z.1)^(-a-3)) := by ring
    _ ≤ _ := by
      rw [barrierPhi_eq]
      exact mul_le_mul_of_nonneg_left (barrierPsi_lower ha hR hbR hz hx) (sq_nonneg _)

theorem barrierPsi_le_one (ha : 0 < a) (hb : 0 < b) (hbR : b < R)
    (hz : z ∈ forwardDomain n) : barrierPsi a R b z ≤ 1 := by
  have hR := hb.trans hbR
  have ht := time_mul_barrierF_one ha hR hz (show 1 ≤ 3 by decide)
  rw [pow_one] at ht
  exact (mul_le_of_le_one_left (mul_nonneg (show 0 ≤ z.1 from hz) (barrierF_pos a hR hz).le)
    (smoothCut_le_one (neg_lt_neg hbR) _)).trans ht

theorem barrierPhi_le_one (ha : 0 < a) (hb : 0 < b) (hbR : b < R)
    (hz : z ∈ forwardDomain n) : barrierPhi a R b z ≤ 1 :=
  (barrierPhi_bounds ha hb hbR hz).2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hz) (neg_nonpos.mpr ha.le))

end Strauss.High.Grid
end
