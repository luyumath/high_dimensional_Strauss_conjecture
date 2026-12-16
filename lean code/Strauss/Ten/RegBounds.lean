module

public import Strauss.Ten.RegPower

/-! Lemma 5.A5(4). A common bound on the monomials of the regularized derivatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {δ y p D : ℝ} {i r l : ℕ}

theorem regBase_comp (hδ : 0 < δ) (y : ℝ) :
    (|y|+δ)^2 / 2 ≤ regBase δ y ∧ regBase δ y ≤ (|y|+δ)^2 := by
  have h := add_sq_le (a := |y|) (b := δ)
  rw [sq_abs] at h
  unfold regBase
  constructor
  · linarith
  · nlinarith [sq_abs y, mul_nonneg (abs_nonneg y) hδ.le]

theorem regBase_bound (hδ : 0 < δ) (hp : 0 ≤ p) (y : ℝ) (i : ℕ) :
    regBase δ y ^ (p/2-i) ≤ (|y|+δ)^p / (((|y|+δ)^2 / 2)^i) := by
  have hb := regBase_pos hδ y
  have hd : 0 < |y|+δ := by positivity
  obtain ⟨hl,hu⟩ := regBase_comp hδ y
  rw [Real.rpow_sub_natCast hb.ne']
  have htop := Real.rpow_le_rpow hb.le hu (by positivity : 0 ≤ p/2)
  rw [sq_half_power hd.le] at htop
  exact div_le_div₀ (by positivity) htop (by positivity) (pow_le_pow_left₀ (by positivity) hl i)

theorem reg_scale_eq (hD : 0 < D) (p : ℝ) (he : r+l = 2*i) :
    D^r * (D^p / ((D^2/2)^i)) = 2^i * D^(p-l) := by
  rw [Real.rpow_sub_natCast hD.ne', div_pow, ← pow_mul, ← he, pow_add]
  field_simp

theorem reg_monomial (hδ : 0 < δ) (hp : 0 ≤ p) (c y : ℝ) (he : r+l = 2*i) :
    |c*y^r*regBase δ y^(p/2-i)| ≤ |c| * 2^i*(|y|+δ)^(p-l) := by
  have hD : 0 < |y|+δ := by positivity
  have hB := regBase_pos hδ y
  rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (Real.rpow_nonneg hB.le (p/2-i))]
  calc
    _ ≤ |c| * (|y|+δ)^r * ((|y|+δ)^p / (((|y|+δ)^2/2)^i)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right hδ.le) _) (abs_nonneg _))
          (regBase_bound hδ hp y i) (Real.rpow_nonneg hB.le _) (by positivity)
    _ = _ := by rw [mul_assoc, reg_scale_eq hD p he, ← mul_assoc]

def regConst (p : ℝ) : ℝ :=
  1 + |p| * 2 + |p*(p-2)| * 4 + |3*p*(p-2)| * 4 + |p*(p-2)*(p-4)| * 8

theorem regConst_pos (p : ℝ) : 0 < regConst p := by
  unfold regConst
  positivity

theorem regPower_bound (hδ : 0 < δ) (hp : 0 ≤ p) (hl : 1 ≤ l) (hu : l ≤ 3) (y : ℝ) :
    |iteratedDeriv l (regPower p δ) y| ≤ regConst p * (|y|+δ)^(p-l) := by
  have hD : 0 < |y|+δ := by positivity
  have h₁ : |p| * 2 ≤ regConst p := by
    unfold regConst
    linarith [abs_nonneg (p*(p-2)), abs_nonneg (3*p*(p-2)), abs_nonneg (p*(p-2)*(p-4))]
  have h₂ : |p| * 2 + |p*(p-2)| * 4 ≤ regConst p := by
    unfold regConst
    linarith [abs_nonneg (3*p*(p-2)), abs_nonneg (p*(p-2)*(p-4))]
  have h₃ : |3*p*(p-2)| * 4 + |p*(p-2)*(p-4)| * 8 ≤ regConst p := by
    unfold regConst
    linarith [abs_nonneg p, abs_nonneg (p*(p-2))]
  rcases (show l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl
  · rw [regPower_first hδ]
    have h := reg_monomial hδ hp p y (by decide : 1+1 = 2*1)
    norm_num only [Nat.cast_one, pow_one] at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  · rw [regPower_second hδ]
    have h₀ := reg_monomial hδ hp p y (by decide : 0+2 = 2*1)
    have h := reg_monomial hδ hp (p*(p-2)) y (by decide : 2+2 = 2*2)
    norm_num only [Nat.cast_one, Nat.cast_ofNat, pow_one, pow_zero, mul_one,
      show (2:ℝ)^2 = 4 by norm_num] at h₀ h ⊢
    refine (abs_add_le _ _).trans ((add_le_add h₀ h).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  · rw [regPower_third hδ]
    have h₀ := reg_monomial hδ hp (3*p*(p-2)) y (by decide : 1+3 = 2*2)
    have h := reg_monomial hδ hp (p*(p-2)*(p-4)) y (by decide : 3+3 = 2*3)
    norm_num only [Nat.cast_ofNat, pow_one, show (2:ℝ)^2 = 4 by norm_num,
      show (2:ℝ)^3 = 8 by norm_num] at h₀ h ⊢
    refine (abs_add_le _ _).trans ((add_le_add h₀ h).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right h₃ (by positivity)

end Strauss.Ten
