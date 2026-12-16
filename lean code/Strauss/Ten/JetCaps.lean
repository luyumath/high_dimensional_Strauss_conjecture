module

public import Strauss.Ten.PowerSmall

/-! Lemma 5.A5(2). The truncated Taylor coefficients in the large-step estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {μ p t h x y z B : ℝ} {w : ℝ → ℝ} {m j l : ℕ}

def capPower (μ y : ℝ) : ℝ := min 1 (y^μ)

theorem capPower_nonneg (μ : ℝ) (hy : 0 ≤ y) : 0 ≤ capPower μ y :=
  le_min zero_le_one (Real.rpow_nonneg hy _)

theorem capPower_le (hμ : 1 ≤ μ) (hy : 0 ≤ y) : capPower μ y ≤ y := by
  rcases le_total y 1 with h | h
  · exact (min_le_right _ _).trans (Real.rpow_le_self_of_le_one hy h hμ)
  · exact (min_le_left _ _).trans h

theorem capPower_bound (hμ : 0 ≤ μ) (hp : μ ≤ p) (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hy : 0 ≤ y) (hty : t ≤ 194*y) : t^p ≤ (194:ℝ)^μ * capPower μ y := by
  have h1 : 1 ≤ (194:ℝ)^μ := Real.one_le_rpow (by norm_num) hμ
  unfold capPower
  rcases le_total 1 (y^μ) with h | h
  · rw [min_eq_left h, mul_one]
    exact (Real.rpow_le_one ht ht₁ (hμ.trans hp)).trans h1
  · rw [min_eq_right h, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 194) hy]
    exact (Real.rpow_le_rpow_of_exponent_ge' ht ht₁ hμ hp).trans
      (Real.rpow_le_rpow ht hty hμ)

def jetCaps (m : ℕ) (μ : ℝ) (w : ℝ → ℝ) (x h : ℝ) : ℝ :=
  ∑ j ∈ Icc 1 m, capPower μ (jetSize w x j * h^j)

theorem jetCaps_nonneg (m : ℕ) (μ : ℝ) (w : ℝ → ℝ) (x : ℝ) (hh : 0 ≤ h) :
    0 ≤ jetCaps m μ w x h :=
  sum_nonneg fun _ _ ↦ capPower_nonneg μ (mul_nonneg (jetSize_nonneg _ _ _) (pow_nonneg hh _))

theorem jetCap_le (μ : ℝ) (w : ℝ → ℝ) (x : ℝ) (hh : 0 ≤ h) (hj : j ∈ Icc 1 m) :
    capPower μ (jetSize w x j * h^j) ≤ jetCaps m μ w x h :=
  single_le_sum (f := fun i ↦ capPower μ (jetSize w x i * h^i))
    (fun _ _ ↦ capPower_nonneg μ (mul_nonneg (jetSize_nonneg _ _ _) (pow_nonneg hh _))) hj

theorem jet_displacement (hm : m ≤ 3) (hh : 0 ≤ h) (hl : l ≤ 4) (hB : 0 ≤ B)
    (hmx : ∀ i ∈ Icc 1 m, jetSize w x i * h^i ≤ B) :
    |taylorAt m w x (l*h) - w x| ≤ 192*B := by
  have term : ∀ i ∈ Icc 1 m, jetSize w x i * |(l:ℝ)*h|^i ≤ 64*B := by
    intro i hi
    have hi3 := (mem_Icc.mp hi).2.trans hm
    have h4 : (l:ℝ) ≤ 4 := by exact_mod_cast hl
    have h64 : (l:ℝ)^i ≤ 64 := (pow_le_pow_left₀ (Nat.cast_nonneg l) h4 i).trans
      ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hi3).trans_eq (by norm_num))
    rw [abs_of_nonneg (by positivity), mul_pow, mul_left_comm]
    exact mul_le_mul h64 (hmx i hi) (mul_nonneg (jetSize_nonneg _ _ _) (pow_nonneg hh _))
      (by norm_num)
  refine (taylorAt_tail_le m w x (l*h)).trans ((sum_le_card_nsmul _ _ _ term).trans ?_)
  rw [nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have h3 : (m:ℝ) ≤ 3 := by exact_mod_cast hm
  exact (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 64*B)).trans_eq (by ring)

theorem jet_max_bound (hm : m ≤ 3) (hh : 0 ≤ h) (hl : l ≤ 4)
    (h₀ : |w x| ≤ B) (hmx : ∀ i ∈ Icc 1 m, jetSize w x i * h^i ≤ B)
    (he : taylorErrorSum m w x h ≤ B) : |w (x+l*h)| ≤ 194*B := by
  have h₁ := (abs_sub_abs_le_abs_sub (w (x+l*h)) (taylorAt m w x (l*h))).trans
    ((taylorError_le_sum m w x h hl).trans he)
  have h₂ := (abs_sub_abs_le_abs_sub (taylorAt m w x (l*h)) (w x)).trans
    (jet_displacement hm hh hl ((abs_nonneg _).trans h₀) hmx)
  linarith

end Strauss.Ten
