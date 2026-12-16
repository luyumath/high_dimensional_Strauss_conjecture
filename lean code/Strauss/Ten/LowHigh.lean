module

public import Strauss.Ten.DerivSquare
public import Strauss.Free.Vendor.ApproximationSpaces.Sequences.Dyadic

/-! Frequency selection, low geometric sum and the Cauchy–Schwarz tail in Lemma 5.A3 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem dyadic_pow (a : ℝ) (N : ℕ) : dyadic a N = ((2 : ℝ) ^ a) ^ N :=
  Real.rpow_mul_natCast zero_le_two a N

theorem dyadic_add_index (a : ℝ) (l J : ℕ) :
    dyadic a (l + J) = dyadic a l * dyadic a J := by
  rw [dyadic_pow, dyadic_pow, dyadic_pow, pow_add]

theorem choose_frequency {s B : ℝ} (hs : 0 < s) (hB : 1 ≤ B) :
    ∃ N : ℕ, dyadic s N ≤ B ∧ B < dyadic s (N + 1) := by
  simpa only [dyadic_pow] using exists_nat_pow_near hB (Real.one_lt_rpow one_lt_two hs)

def lowConst (a : ℝ) : ℝ := 2 ^ a * (2 ^ a - 1)⁻¹

theorem lowConst_pos {a : ℝ} (ha : 0 < a) : 0 < lowConst a :=
  mul_pos (by positivity) (inv_pos.mpr (sub_pos.mpr (Real.one_lt_rpow one_lt_two ha)))

theorem sum_dyadic_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∑ l ∈ range (N + 1), dyadic a l ≤ lowConst a * dyadic a N := by
  have hp : 1 < (2 : ℝ) ^ a := Real.one_lt_rpow one_lt_two ha
  have ht : 1 < ENNReal.ofReal ((2 : ℝ) ^ a) := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff
      (zero_lt_one.trans hp)).mpr hp
  have h := ENNReal.sum_range_pow_le_pow_mul_inv ht.le ENNReal.ofReal_ne_top (N + 1)
  have hf := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ht).ne')) h
  rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le ht.le ENNReal.ofReal_ne_top, ENNReal.toReal_one] at hf
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofReal (zero_lt_one.trans hp).le] at hf
  simp only [dyadic_pow]
  exact hf.trans_eq (by rw [lowConst, pow_succ]; ring)

/-- B is used only at points where the nonnegative extended sum is finite. -/
def weightedRoot (a : ℝ) (v : ℕ → ℂ) : ℝ := Real.sqrt (∑' l, (dyadic a l * ‖v l‖) ^ 2)

theorem weightedRoot_nonneg (a : ℝ) (v : ℕ → ℂ) : 0 ≤ weightedRoot a v :=
  Real.sqrt_nonneg _

theorem weightedRoot_sq {a : ℝ} {v : ℕ → ℂ} (hv : weightedSquare a v < ⊤) :
    ENNReal.ofReal (weightedRoot a v ^ 2) = weightedSquare a v := by
  rw [weightedRoot, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _), weightedSquare_eq hv]

theorem hasSum_dyadic_tail {a : ℝ} (ha : 0 < a) (J : ℕ) :
    HasSum (fun l ↦ dyadic (-a) (l + J) ^ (2 : ℝ))
      ((embedConst a * dyadic (-a) J) ^ (2 : ℝ)) := by
  simpa only [Real.rpow_two, dyadic_add_index, mul_pow] using
    (hasSum_dyadic_inv_sq ha).mul_right (dyadic (-a) J ^ 2)

theorem cauchy_tail {a : ℝ} (ha : 0 < a) {v : ℕ → ℂ}
    (hv : weightedSquare a v < ⊤) (J : ℕ) :
    Summable (fun l ↦ ‖v (l + J)‖) ∧
      ∑' l, ‖v (l + J)‖ ≤ embedConst a * dyadic (-a) J * weightedRoot a v := by
  let w := fun l ↦ dyadic a l * ‖v l‖
  let B := Real.sqrt (∑' l, w (l + J) ^ 2)
  have hw : Summable (fun l ↦ w l ^ 2) := summable_of_weightedSquare hv
  have hs := (summable_nat_add_iff J).mpr hw
  have hb : B ≤ weightedRoot a v := by
    apply Real.sqrt_le_sqrt
    exact (le_add_of_nonneg_left (sum_nonneg (s := range J)
      (f := fun i ↦ w i ^ 2) (fun _ _ ↦ sq_nonneg _))).trans_eq (hw.sum_add_tsum_nat_add J)
  have hh : HasSum (fun l ↦ w (l + J) ^ (2 : ℝ)) (B ^ (2 : ℝ)) := by
    simp only [Real.rpow_two, B, Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact hs.hasSum
  have hA := mul_nonneg (embedConst_pos ha).le (dyadic_pos (-a) J).le
  obtain ⟨C, _, hC, hc⟩ := Real.inner_le_Lp_mul_Lq_hasSum_of_nonneg
    Real.HolderConjugate.two_two hA (Real.sqrt_nonneg _)
    (fun l ↦ (dyadic_pos (-a) (l + J)).le)
    (fun l ↦ mul_nonneg (dyadic_pos a (l + J)).le (norm_nonneg (v (l + J))))
    (hasSum_dyadic_tail ha J) hh
  have he (l : ℕ) : dyadic (-a) l * (dyadic a l * ‖v l‖) = ‖v l‖ := by
    rw [dyadic_neg, inv_mul_cancel_left₀ (dyadic_pos a l).ne']
  simp only [he] at hc
  exact ⟨hc.summable, hc.tsum_eq.trans_le (hC.trans (mul_le_mul_of_nonneg_left hb hA))⟩

end Strauss.Ten
