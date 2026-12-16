module

public import Strauss.Ten.StepEnds

/-! Lemma 5.A5(2). At the transition a h^j = 1 the two integrals have the same scale. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s μ a R : ℝ} {j : ℕ}

def capRadius (a : ℝ) (j : ℕ) : ℝ := a ^ (-((j:ℝ)⁻¹))

theorem capRadius_pos (ha : 0 < a) (j : ℕ) : 0 < capRadius a j :=
  Real.rpow_pos_of_pos ha _

theorem capRadius_eq (ha : 0 < a) (hj : 0 < j) :
    a * (capRadius a j)^j = 1 := by
  rw [capRadius, Real.rpow_neg ha.le, inv_pow, Real.rpow_inv_natCast_pow ha.le hj.ne',
    mul_inv_cancel₀ ha.ne']

theorem capRadius_power (ha : 0 < a) (j : ℕ) (s : ℝ) :
    (capRadius a j)^(-(2*s)) = a^(2*s / j) := by
  rw [capRadius, ← Real.rpow_mul ha.le]
  congr 1
  ring

theorem capPower_before (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hcut : a * R^j = 1)
    {h : ℝ} (hh : h ∈ Ioo 0 R) :
    (capPower μ (a*h^j))^2 = a^(2*μ) * h^((j:ℝ)*(2*μ)) := by
  have h0 := mul_nonneg ha (pow_nonneg hh.1.le j)
  have h1 : a*h^j ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.1.le hh.2.le j) ha).trans_eq hcut
  rw [capPower, min_eq_right (Real.rpow_le_one h0 h1 hμ), sq_rpow_eq h0,
    Real.mul_rpow ha (pow_nonneg hh.1.le j), Real.rpow_natCast_mul hh.1.le]

theorem capPower_after (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hR : 0 < R) (hcut : a * R^j = 1)
    {h : ℝ} (hh : h ∈ Ioi R) :
    capPower μ (a*h^j) = 1 := by
  have h1 : 1 ≤ a*h^j :=
    hcut.ge.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (le_of_lt hh) j) ha)
  exact min_eq_left (Real.one_le_rpow h1 hμ)

theorem stepMass_cap_low (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hR : 0 < R)
    (hcut : a * R^j = 1) (hq : 2*s < (j:ℝ)*(2*μ)) :
    stepMass s (Ioo 0 R) (fun h ↦ capPower μ (a*h^j)) =
      ENNReal.ofReal (R^(-(2*s)) / ((j:ℝ)*(2*μ)-2*s)) := by
  rw [stepMass_low hR (Real.rpow_nonneg ha _) hq (fun _ hh ↦ capPower_before hμ ha hcut hh),
    sub_eq_add_neg _ (2*s), Real.rpow_add hR, Real.rpow_natCast_mul hR.le, ← mul_assoc,
    ← Real.mul_rpow ha (pow_nonneg hR.le _), hcut, Real.one_rpow, one_mul]

theorem stepMass_cap_high (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hR : 0 < R)
    (hcut : a * R^j = 1) (hs : 0 < s) :
    stepMass s (Ioi R) (fun h ↦ capPower μ (a*h^j)) =
      ENNReal.ofReal (R^(-(2*s)) / (2*s)) := by
  have he : ∀ h ∈ Ioi R, (capPower μ (a*h^j))^2 = 1 * h^(0:ℝ) := by
    intro h hh
    rw [capPower_after hμ ha hR hcut hh, one_pow, Real.rpow_zero, one_mul]
  rw [stepMass_high hR zero_le_one (by linarith : 0 < 2*s) he, zero_sub, one_mul, sub_zero]

theorem stepMass_cap (hs : 0 < s) (hμ : s < 2*μ) (hj : 2 ≤ j) (ha : 0 ≤ a) :
    stepMass s (Ioi 0) (fun h ↦ capPower μ (a*h^j)) =
      ENNReal.ofReal (a^(2*s/j) * (1/(2*(j:ℝ)*μ-2*s) + 1/(2*s))) := by
  have hμ₀ : 0 < μ := by linarith
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := by linarith
  have hq : 2*s < (j:ℝ)*(2*μ) := by nlinarith
  rcases ha.eq_or_lt with rfl | ha'
  · simp [stepMass, capPower, Real.zero_rpow hμ₀.ne', Real.zero_rpow
      (by positivity : 2*s/(j:ℝ) ≠ 0)]
  have hR := capRadius_pos ha' j
  have hcut := capRadius_eq ha' (by omega : 0 < j)
  rw [stepMass_split _ _ hR.le, stepMass_cap_low hμ₀.le ha hR hcut hq,
    stepMass_cap_high hμ₀.le ha hR hcut hs, capRadius_power ha',
    ← ENNReal.ofReal_add (div_nonneg (by positivity) (by linarith)) (by positivity)]
  congr 1
  rw [show (j:ℝ)*(2*μ) = 2*(j:ℝ)*μ by ring]
  ring

end Strauss.Ten
