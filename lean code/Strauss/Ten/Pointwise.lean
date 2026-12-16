module

public import Strauss.Ten.LowHigh

/-! Pointwise interpolation of a convergent derivative expansion, Lemma 5.A3 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {a j s C : ℝ} {v : ℕ → ℂ} {z : ℂ}

theorem norm_limit_le_tsum (hv : Summable (fun l ↦ ‖v l‖))
    (hz : Tendsto (fun N ↦ ∑ l ∈ range N, v l) atTop (𝓝 z)) :
    ‖z‖ ≤ ∑' l, ‖v l‖ := by
  refine le_of_tendsto hz.norm (Eventually.of_forall fun N ↦ ?_)
  exact (norm_sum_le _ _).trans (hv.sum_le_tsum _ (fun _ _ ↦ norm_nonneg _))

theorem low_high_sum (ha : 0 < a) (hv : weightedSquare a v < ⊤)
    (hz : Tendsto (fun N ↦ ∑ l ∈ range N, v l) atTop (𝓝 z))
    (hl : ∀ l, ‖v l‖ ≤ C * dyadic j l) (N : ℕ) :
    ‖z‖ ≤ C * ∑ l ∈ range (N + 1), dyadic j l +
      embedConst a * dyadic (-a) (N + 1) * weightedRoot a v := by
  have hu : Summable (fun l ↦ ‖v l‖) := (cauchy_tail ha hv 0).1
  refine (norm_limit_le_tsum hu hz).trans ?_
  rw [← hu.sum_add_tsum_nat_add (N + 1), Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun i _ ↦ hl i) (cauchy_tail ha hv _).2

theorem low_high_bound (ha : 0 < a) (hj : 0 < j) (hC : 0 < C) (hv : weightedSquare a v < ⊤)
    (hz : Tendsto (fun N ↦ ∑ l ∈ range N, v l) atTop (𝓝 z))
    (hl : ∀ l, ‖v l‖ ≤ C * dyadic j l) (N : ℕ) :
    ‖z‖ ≤ C * lowConst j * dyadic j N +
      embedConst a * (dyadic (-a) N * weightedRoot a v) := by
  refine (low_high_sum ha hv hz hl N).trans ?_
  have hd : dyadic (-a) (N + 1) ≤ dyadic (-a) N := by
    rw [dyadic, dyadic]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    push_cast
    linarith
  rw [mul_assoc C, ← mul_assoc (embedConst a)]
  exact add_le_add (mul_le_mul_of_nonneg_left (sum_dyadic_le hj N) hC.le)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (embedConst_pos ha).le)
      (weightedRoot_nonneg _ _))

theorem frequency_head {B : ℝ} {N : ℕ} (hs : 0 < s) (hj : 0 < j) (h : dyadic s N ≤ B) :
    dyadic j N ≤ B ^ (j / s) := by
  have hle := Real.rpow_le_rpow (dyadic_pos _ _).le h (div_pos hj hs).le
  rw [dyadic_eq, ← Real.rpow_mul (by positivity : 0 ≤ (2:ℝ)^N), mul_div_cancel₀ _ hs.ne',
    ← dyadic_eq] at hle
  exact hle

theorem frequency_tail {B : ℝ} {N : ℕ} (h : B < dyadic s (N + 1)) (j : ℝ) :
    dyadic (-(s - j)) N * B ≤ 2 ^ s * dyadic j N := by
  refine (mul_le_mul_of_nonneg_left h.le (dyadic_pos (-(s-j)) N).le).trans_eq ?_
  rw [dyadic_add_index, ← mul_assoc, ← dyadic_add, show -(s-j) + s = j by ring,
    dyadic_pow s 1, pow_one, mul_comm]

def pointConst (s j C : ℝ) : ℝ := C * lowConst j + embedConst (s - j) * 2 ^ s

theorem pointConst_pos (hj : 0 < j) (hjs : j < s) (hC : 0 < C) : 0 < pointConst s j C :=
  add_pos (mul_pos hC (lowConst_pos hj))
    (mul_pos (embedConst_pos (sub_pos.mpr hjs)) (by positivity))

theorem pointwise_interpolation (hj : 0 < j) (hjs : j < s) (hC : 0 < C)
    (hv : weightedSquare (s - j) v < ⊤)
    (hz : Tendsto (fun N ↦ ∑ l ∈ range N, v l) atTop (𝓝 z))
    (hl : ∀ l, ‖v l‖ ≤ C * dyadic j l) :
    ‖z‖ ≤ pointConst s j C * weightedRoot (s - j) v ^ (j / s) := by
  have hs := hj.trans hjs
  have ha := sub_pos.mpr hjs
  have he := embedConst_pos ha
  have hc := mul_pos hC (lowConst_pos hj)
  have hB := weightedRoot_nonneg (s - j) v
  rcases le_or_gt 1 (weightedRoot (s - j) v) with h | h
  · obtain ⟨N, hN, hN'⟩ := choose_frequency hs h
    refine (low_high_bound ha hj hC hv hz hl N).trans ?_
    have hh := frequency_head hs hj hN
    rw [pointConst, add_mul, mul_assoc (embedConst _)]
    exact add_le_add (mul_le_mul_of_nonneg_left hh hc.le)
      (mul_le_mul_of_nonneg_left ((frequency_tail hN' j).trans
        (mul_le_mul_of_nonneg_left hh (by positivity))) he.le)
  · obtain ⟨hS, hle⟩ := cauchy_tail ha hv 0
    have hsum : ‖z‖ ≤ embedConst (s-j) * weightedRoot (s-j) v := by
      simpa only [Nat.add_zero, dyadic_pow _ 0, pow_zero, mul_one] using
        (norm_limit_le_tsum (v := v) hS hz).trans hle
    have hpow : weightedRoot (s-j) v ≤ weightedRoot (s-j) v ^ (j/s) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' hB h.le
        (div_pos hj hs).le ((div_lt_one hs).mpr hjs).le
    refine hsum.trans (mul_le_mul ?_ hpow hB (pointConst_pos hj hjs hC).le)
    exact (le_mul_of_one_le_right he.le
      (Real.one_le_rpow one_le_two hs.le)).trans (le_add_of_nonneg_left hc.le)

end Strauss.Ten
