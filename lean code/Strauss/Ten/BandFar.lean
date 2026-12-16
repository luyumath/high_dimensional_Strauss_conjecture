module

public import Strauss.Ten.BandSplit

/-! Finite overlap, the maximal partial sum and the smooth L⁴ endpoint of Lemma 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem secondNorm_add_le (f g : Schwartz10) :
    secondNorm (f + g) ≤ secondNorm f + secondNorm g := by
  change ‖SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (Space 10)) (f + g)‖ ≤ _
  rw [map_add]
  exact norm_add_le _ _

set_option maxHeartbeats 600000 in
theorem farSum_sq {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ)
    (m : ℤ) {D : ℝ} (hd : ∀ k, fourthNorm (partialBand s a k) ≤ D) :
    secondNorm (∑ j ∈ lowerSet s m, farBand s a j) ^ 2 ≤ 7 * bandSq s a * D^2 := by
  rw [secondNorm,toLp_sum,mul_assoc]
  have hh := almost_orthogonal (g := fun j ↦ (farBand s a j).toLp 2)
    (farBand_located ha s) (lowerSet s m)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 7))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (bandSq_mono (t := lowerSet s m) (Finset.filter_subset _ s) a) (sq_nonneg D))
  rw [bandSq,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (secondNorm_nonneg (farBand s a j)) ((band_product_le (a j) (partialBand s a (j-6))).trans
    (mul_le_mul_of_nonneg_left (hd (j-6)) (fourthNorm_nonneg (a j)))) 2

theorem farSum_bound {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ)
    (m : ℤ) {D : ℝ} (hd : ∀ k, fourthNorm (partialBand s a k) ≤ D) :
    secondNorm (∑ j ∈ lowerSet s m, farBand s a j) ≤ 3 * √(bandSq s a) * D := by
  have hD := (fourthNorm_nonneg _).trans (hd m)
  refine le_of_sq_le_sq ((farSum_sq ha s m hd).trans ?_) (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (bandSq_nonneg s a)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (bandSq_nonneg s a)) (sq_nonneg _)

theorem partialBand_bound {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ)
    (m : ℤ) {D : ℝ} (hd : ∀ k, fourthNorm (partialBand s a k) ≤ D) :
    fourthNorm (partialBand s a m)^2 ≤ 11 * bandSq s a + 6 * √(bandSq s a) * D := by
  rw [← band_square_eq,partialBand_split]
  have hn := (nearSum_bound (lowerSet s m) a).trans
    (mul_le_mul_of_nonneg_left (bandSq_mono (Finset.filter_subset _ s) a) (by norm_num : (0:ℝ) ≤ 11))
  have hf := farSum_bound ha s m hd
  refine (secondNorm_add_le _ _).trans ?_
  refine (add_le_add (secondNorm_add_le _ _) hf).trans ?_
  linarith

theorem absorb_partialBand {B D : ℝ} (hb : 0 ≤ B) (h : D ^ 2 ≤ 11 * B^2 + 6 * B * D) :
    D^2 ≤ 29 * B^2 + D^2/2 ∧ D ≤ 8 * B := by
  have he : D^2 ≤ 29 * B^2 + D^2/2 := by nlinarith [sq_nonneg (D - 6 * B)]
  exact ⟨he,le_of_sq_le_sq (by nlinarith [sq_nonneg B]) (by positivity)⟩

theorem band_four_smooth {a : ℤ → Schwartz10} (ha : ShellFamily a) (s : Finset ℤ) :
    fourthNorm (∑ j ∈ s, a j) ≤ 8 * √(bandSq s a) := by
  obtain ⟨m,hm⟩ := partialBand_max s a
  obtain ⟨k,hk⟩ := partialBand_all s a
  rw [← hk]
  refine (hm k).trans (absorb_partialBand (Real.sqrt_nonneg _) ?_).2
  rw [Real.sq_sqrt (bandSq_nonneg s a)]
  exact partialBand_bound ha s m hm

end Strauss.Ten
