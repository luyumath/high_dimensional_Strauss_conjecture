module

public import Strauss.Ten.JetRadius

/-! Lemma 5.A5(1). The Taylor polynomial stays away from zero up to four steps. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {x z R : ℝ} {j m : ℕ}

theorem taylorAt_sum (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) :
    taylorAt m w x z = ∑ j ∈ range (m+1), jetCoeff w x j * z^j := by
  simp only [taylorAt, jetCoeff, div_mul_eq_mul_div]

theorem taylorAt_tail (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) :
    taylorAt m w x z - w x = ∑ j ∈ Icc 1 m, jetCoeff w x j * z^j := by
  simp only [taylorAt_sum]
  induction m with
  | zero => simp [jetCoeff, iteratedDeriv_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_Icc_succ_top (by omega), ← ih]
    ring

theorem taylorAt_tail_le (m : ℕ) (w : ℝ → ℝ) (x z : ℝ) :
    |taylorAt m w x z - w x| ≤ ∑ j ∈ Icc 1 m, jetSize w x j * |z|^j := by
  rw [taylorAt_tail]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_mul, abs_pow, jetSize]

theorem taylorAt_flat (h : ∀ j ∈ Icc 1 m, jetSize w x j = 0) (z : ℝ) :
    taylorAt m w x z = w x := by
  have h' := taylorAt_tail_le m w x z
  rw [sum_eq_zero (fun j hj ↦ by rw [h j hj, zero_mul])] at h'
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h')

theorem jet_geometric (m : ℕ) : (∑ j ∈ Icc 1 m, (1/4:ℝ)^j) ≤ 1/3 := by
  have he : Icc 1 m = Ico 1 (m+1) := by
    ext j
    rw [mem_Icc, mem_Ico]
    omega
  rw [he]
  have h := geom_sum_Ico_mul_neg (1/4:ℝ) (by omega : 1 ≤ m+1)
  have h0 : 0 ≤ (1/4:ℝ)^(m+1) := by positivity
  linarith

theorem jet_term_le (hb : jetBound m |w x| (jetSize w x) R) (hj : j ∈ Icc 1 m)
    (hz : |z| ≤ 4*R) :
    jetSize w x j * |z|^j ≤ |w x| * (1/4:ℝ)^j := by
  calc
    _ ≤ jetSize w x j * (16*R*(1/4))^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)
        (jetSize_nonneg _ _ _)
    _ = jetSize w x j * (16*R)^j * (1/4:ℝ)^j := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hb j hj) (by positivity)

theorem taylorAt_close (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) :
    |taylorAt m w x z - w x| ≤ |w x| * ∑ j ∈ Icc 1 m, (1/4:ℝ)^j ∧
    |taylorAt m w x z - w x| ≤ |w x| / 3 := by
  have h := (taylorAt_tail_le m w x z).trans (sum_le_sum fun j hj ↦ jet_term_le hb hj hz)
  rw [← mul_sum] at h
  exact ⟨h, h.trans ((mul_le_mul_of_nonneg_left (jet_geometric m) (abs_nonneg _)).trans_eq
    (by ring))⟩

theorem taylorAt_range (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) :
    2/3 * |w x| ≤ |taylorAt m w x z| ∧ |taylorAt m w x z| ≤ 4/3 * |w x| := by
  have h := (taylorAt_close hb hz).2
  have h₁ := abs_sub_abs_le_abs_sub (taylorAt m w x z) (w x)
  have h₂ := abs_sub_abs_le_abs_sub (w x) (taylorAt m w x z)
  rw [abs_sub_comm] at h₂
  constructor <;> linarith

theorem taylorAt_ne_zero (hA : 0 < |w x|) (hb : jetBound m |w x| (jetSize w x) R)
    (hz : |z| ≤ 4*R) : taylorAt m w x z ≠ 0 := by
  exact abs_pos.mp (lt_of_lt_of_le (by positivity) (taylorAt_range hb hz).1)

end Strauss.Ten
