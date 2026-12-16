module

public import Strauss.High.BarrierProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise upper bounds and support of the auxiliary functions. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barrierQ_ge (hR : 0 < R) (hz : z ∈ forwardDomain n) :
    (1+z.1)^2 ≤ barrierQ R z :=
  (pow_le_pow_left₀ (add_nonneg zero_le_one hz) (le_add_of_nonneg_right hR.le) 2).trans
    (le_add_of_nonneg_right (sq_nonneg _))

theorem time_sq_le_barrierQ (hR : 0 < R) (hz : z ∈ forwardDomain n) :
    z.1^2 ≤ barrierQ R z :=
  (pow_le_pow_left₀ hz (le_add_of_nonneg_left zero_le_one) 2).trans (barrierQ_ge hR hz)

theorem barrier_sq_power (a : ℝ) (ht : 0 ≤ t) :
    (t^2)^(-(a+3)/2) = t^(-a-3) :=
  (Real.rpow_natCast_mul ht 2 _).symm.trans (congrArg (fun y : ℝ => t^y) (by norm_num; ring))

theorem barrierF_upper (ha : 0 < a) (hR : 0 < R) (hz : z ∈ forwardDomain n) :
    barrierF a R z ≤ (1+z.1)^(-a-3) :=
  have ht : 0 < 1+z.1 := add_pos_of_pos_of_nonneg zero_lt_one hz
  (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht) (barrierQ_ge hR hz)
    (show -(a+3)/2 ≤ 0 by linarith)).trans_eq (barrier_sq_power a ht.le)

theorem time_mul_barrierF (ha : 0 < a) (hR : 0 < R) (hz : z ∈ forwardDomain n)
    {k : ℕ} (hk : k ≤ 3) :
    z.1^k * barrierF a R z ≤ (1+z.1)^(-a) :=
  have ht : 0 < 1+z.1 := add_pos_of_pos_of_nonneg zero_lt_one hz
  calc
    _ ≤ (1+z.1)^k * (1+z.1)^(-a-3) :=
      mul_le_mul (pow_le_pow_left₀ hz (le_add_of_nonneg_left zero_le_one) k)
        (barrierF_upper ha hR hz) (barrierF_pos a hR hz).le (pow_nonneg ht.le _)
    _ = (1+z.1)^((k:ℝ)+(-a-3)) := by rw [Real.rpow_add ht,Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right hz)
      (by linarith [show (k:ℝ) ≤ 3 by exact_mod_cast hk])

theorem time_mul_barrierF_one (ha : 0 < a) (hR : 0 < R) (hz : z ∈ forwardDomain n)
    {k : ℕ} (hk : k ≤ 3) : z.1^k * barrierF a R z ≤ 1 :=
  (time_mul_barrierF ha hR hz hk).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hz) (neg_nonpos.mpr ha.le))

theorem barrierPhi_eq (a R b : ℝ) (z : ℝ × Space n) :
    barrierPhi a R b z = z.1^2 * barrierPsi a R b z := by
  unfold barrierPhi barrierPsi
  ring

theorem barrier_outside (a b : ℝ) (hx : z.1+R ≤ ‖z.2‖) :
    barrierPhi a R b z = 0 ∧ barrierPsi a R b z = 0 := by
  simp only [barrierPhi,barrierPsi,coneCut_zero b hx,zero_mul,and_self]

theorem barrierPsi_bounds (ha : 0 < a) (hb : 0 < b) (hbR : b < R) (hz : z ∈ forwardDomain n) :
    0 ≤ barrierPsi a R b z ∧ barrierPsi a R b z ≤ z.1 * (1+z.1)^(-a-3) :=
  have hR := hb.trans hbR
  have h₁ := mul_nonneg (show 0 ≤ z.1 from hz) (barrierF_pos a hR hz).le
  ⟨mul_nonneg (smoothCut_nonneg _ _ _) h₁,
    (mul_le_of_le_one_left h₁ (smoothCut_le_one (neg_lt_neg hbR) _)).trans
      (mul_le_mul_of_nonneg_left (barrierF_upper ha hR hz) hz)⟩

theorem barrierPhi_bounds (ha : 0 < a) (hb : 0 < b) (hbR : b < R) (hz : z ∈ forwardDomain n) :
    0 ≤ barrierPhi a R b z ∧ barrierPhi a R b z ≤ (1+z.1)^(-a) :=
  have hR := hb.trans hbR
  have h₁ := mul_nonneg (pow_nonneg (show 0 ≤ z.1 from hz) 3) (barrierF_pos a hR hz).le
  ⟨mul_nonneg (smoothCut_nonneg _ _ _) h₁,
    (mul_le_of_le_one_left h₁ (smoothCut_le_one (neg_lt_neg hbR) _)).trans
      (time_mul_barrierF ha hR hz le_rfl)⟩

end Strauss.High.Grid
end
