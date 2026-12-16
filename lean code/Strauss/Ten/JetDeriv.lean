module

public import Strauss.Ten.JetRange

/-! Lemma 5.A5(1). Scaled derivative bounds for each term and for the whole Taylor polynomial. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {x z R : ℝ} {i j m : ℕ}

theorem contDiff_taylorAt (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    ContDiff ℝ ∞ (taylorAt m w x) := by
  rw [show taylorAt m w x = _ from funext (taylorAt_sum m w x)]
  exact ContDiff.sum (fun j _ ↦ contDiff_const.mul (contDiff_id.pow j))

theorem taylorAt_iterated (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) (i : ℕ) :
    iteratedDeriv i (taylorAt m w x) z =
    ∑ j ∈ range (m+1), jetCoeff w x j * ((j.descFactorial i : ℝ) * z^(j-i)) := by
  rw [show taylorAt m w x = _ from funext (taylorAt_sum m w x)]
  rw [iteratedDeriv_fun_sum (fun j _ ↦ contDiffAt_const.mul (contDiffAt_id.pow j))]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_pow]

theorem jet_derivative_term (hm : m ≤ 3) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) (hi : 1 ≤ i)
    (hj : j ∈ range (m+1)) :
    |jetCoeff w x j * ((j.descFactorial i : ℝ) * z^(j-i))| * R^i ≤ 6 * |w x| := by
  have hjm := Nat.le_of_lt_succ (mem_range.mp hj)
  rcases lt_or_ge j i with hij | hij
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hij, Nat.cast_zero, zero_mul, mul_zero,
      abs_zero, zero_mul]
    positivity
  have hn : (j.descFactorial i : ℝ) ≤ 6 := by
    have h : j.descFactorial i ≤ 6 := by
      rw [Nat.descFactorial_eq_div hij]
      exact (Nat.div_le_self _ _).trans ((Nat.factorial_le (hjm.trans hm)).trans (by decide))
    exact_mod_cast h
  have hz' : |z|^(j-i) * R^i ≤ (16*R)^j := by
    have hz₀ : |z| ≤ 16*R := by linarith
    have hr₀ : R ≤ 16*R := by linarith
    calc
      _ ≤ (16*R)^(j-i) * (16*R)^i := by gcongr
      _ = _ := by rw [← pow_add, Nat.sub_add_cancel hij]
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.descFactorial i) : (0:ℝ) ≤ _),
    abs_pow]
  calc
    _ = (j.descFactorial i : ℝ) * (jetSize w x j * (|z|^(j-i)*R^i)) := by rw [jetSize]; ring
    _ ≤ 6 * (jetSize w x j * (16*R)^j) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_left hz' (jetSize_nonneg _ _ _))
        (mul_nonneg (jetSize_nonneg _ _ _) (by positivity)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb j (mem_Icc.mpr ⟨hi.trans hij,hjm⟩)) (by norm_num)

theorem taylorAt_derivative (hm : m ≤ 3) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) (hi : 1 ≤ i) :
    |iteratedDeriv i (taylorAt m w x) z| ≤ 24 * |w x| / R^i := by
  apply (le_div_iff₀ (pow_pos hR i)).mpr
  rw [taylorAt_iterated]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_pos hR i).le).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ (fun j hj ↦ jet_derivative_term hm hR hb hz hi hj)).trans ?_
  rw [nsmul_eq_mul, card_range]
  have h : ((m+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : m+1 ≤ 4)
  exact (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 6 * |w x|)).trans_eq (by ring)

end Strauss.Ten
