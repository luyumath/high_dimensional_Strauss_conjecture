module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two scalar power estimates of Section 3.3, including increments through zero. -/

@[expose] public section
noncomputable section
open Set

namespace Strauss.High.Grid

variable {p M v h : ℝ}

/-- Apply the mean value theorem between the two nonnegative moduli. -/
theorem slope_power (hp : 1 < p) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hbd : b ≤ d) (hh : 0 ≤ h) (hba : b - a ≤ h) :
    b ^ p - a ^ p ≤ p * d^(p-1) * h := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  rcases lt_or_ge a b with hab|hab
  · obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (fun y => y ^ p)
      (fun y => p * y ^ (p-1)) hab (Real.continuous_rpow_const hp₀.le).continuousOn
      (fun _ _ => Real.hasDerivAt_rpow_const (Or.inr hp.le))
    have he : p * x ^ (p-1) * (b-a) = b^p - a^p :=
      (eq_div_iff (sub_pos.mpr hab).ne').mp hx'
    have hx₀ : 0 ≤ x := ha.trans hx.1.le
    have hxd := Real.rpow_le_rpow hx₀ (hx.2.le.trans hbd) (sub_nonneg.mpr hp.le)
    exact he.symm.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hxd hp₀.le)
      hba (sub_pos.mpr hab).le (mul_nonneg hp₀.le (Real.rpow_nonneg hd _)))
  · exact (sub_nonpos.mpr (Real.rpow_le_rpow hb hab hp₀.le)).trans
      (mul_nonneg (mul_nonneg hp₀.le (Real.rpow_nonneg hd _)) hh)

def lowerCoeff (p : ℝ) := (3/4 : ℝ)^p - (1/4 : ℝ)^p

def upperCoeff (p : ℝ) :=
  1 + (p * (5 : ℝ)^(p-1) + lowerCoeff p * (4 : ℝ)^(p-1))

theorem coeffs (hp : 1 < p) :
    0 < lowerCoeff p ∧ 1 ≤ upperCoeff p ∧
    p * (5 : ℝ)^(p-1) + lowerCoeff p * (4 : ℝ)^(p-1) ≤ upperCoeff p :=
  have hp₀ := zero_lt_one.trans hp
  have hc : 0 < lowerCoeff p :=
    sub_pos.mpr (Real.rpow_lt_rpow (by norm_num) (by norm_num) hp₀)
  ⟨hc,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left zero_le_one⟩

theorem large_increment (hp : 1 < p) (hv : |v| ≤ M) (hh : 0 ≤ h) (hbig : 4*M ≤ h) :
    lowerCoeff p * h^p ≤ |v+h|^p - |v|^p := by
  have ha : |v| ≤ 1/4 * h := by linarith only [hv,hbig]
  have hb : 3/4 * h ≤ |v+h| := by
    linarith only [(abs_le.mp hv).1,hbig,le_abs_self (v+h)]
  unfold lowerCoeff
  rw [sub_mul, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3/4) hh,
    ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1/4) hh]
  exact sub_le_sub (Real.rpow_le_rpow (by positivity) hb (zero_lt_one.trans hp).le)
    (Real.rpow_le_rpow (abs_nonneg _) ha (zero_lt_one.trans hp).le)

theorem mul_pred_power (hp : 1 < p) (hh : 0 ≤ h) : h^(p-1) * h = h^p :=
  (Real.rpow_add_one' hh (show p - 1 + 1 ≠ 0 by linarith only [hp])).symm.trans
    (by rw [sub_add_cancel])

theorem small_increment (hp : 1 < p) (hM : 0 ≤ M) (hv : |v| ≤ M)
    (hh : 0 ≤ h) (hsmall : h ≤ 4*M) :
    lowerCoeff p * h^p - upperCoeff p * M^(p-1) * h ≤ |v+h|^p - |v|^p := by
  have hback : |v| - |v+h| ≤ h := by
    have h₁ := abs_sub_abs_le_abs_sub v (v+h)
    simpa only [sub_add_cancel_left, abs_neg, abs_of_nonneg hh] using h₁
  have h₁ := slope_power hp (abs_nonneg (v+h)) (abs_nonneg v)
    (by positivity : 0 ≤ 5*M) (by linarith only [hM,hv]) hh hback
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hM] at h₁
  have h₂ := Real.rpow_le_rpow hh hsmall (sub_nonneg.mpr hp.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hM] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ hh) (coeffs hp).1.le
  rw [mul_pred_power hp hh] at h₃
  have h₄ := mul_le_mul_of_nonneg_right (coeffs hp).2.2
    (mul_nonneg (Real.rpow_nonneg hM (p-1)) hh)
  linarith only [h₁,h₃,h₄]

theorem two_powers (hp : 1 < p) (hM : 0 ≤ M) (hv : |v| ≤ M) (hh : 0 ≤ h) :
    lowerCoeff p * h^p - upperCoeff p * M^(p-1) * h ≤ |v+h|^p - |v|^p ∧
    |v+h|^p - |v|^p ≤ upperCoeff p * (h^p + M^(p-1)*h) := by
  have hc : 0 ≤ upperCoeff p := zero_le_one.trans (coeffs hp).2.1
  have hpm : 0 ≤ M^(p-1)*h := by positivity
  have hupper : p * (5 : ℝ)^(p-1) ≤ upperCoeff p :=
    (le_add_of_nonneg_right (mul_nonneg (coeffs hp).1.le
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 4) (p-1)))).trans (coeffs hp).2.2
  have hab : |v+h| - |v| ≤ h := by linarith only [abs_add_le v h,abs_of_nonneg hh]
  have hu (d : ℝ) (hd : 0 ≤ d) (hvd : |v+h| ≤ 5*d) :
      |v+h|^p - |v|^p ≤ upperCoeff p * (d^(p-1)*h) := by
    have h₁ := slope_power hp (abs_nonneg v) (abs_nonneg (v+h))
      (by positivity : 0 ≤ 5*d) hvd hh hab
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 5) hd] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hupper (mul_nonneg (Real.rpow_nonneg hd (p-1)) hh)
    linarith only [h₁,h₂]
  rcases le_or_gt (4*M) h with hbig|hsmall
  · have hi := hu h hh (by linarith only [hab,hv,hbig,hh])
    rw [mul_pred_power hp hh] at hi
    exact ⟨(sub_le_self _ (by positivity)).trans (large_increment hp hv hh hbig),
      hi.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hpm) hc)⟩
  · exact ⟨small_increment hp hM hv hh hsmall.le,
      (hu M hM (by linarith only [hab,hv,hsmall])).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hh _)) hc)⟩

end Strauss.High.Grid
end
