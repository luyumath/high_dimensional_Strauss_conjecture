module

public import Strauss.Ten.BandEnergy
public import Strauss.Ten.GradientSq

/-! Finite overlap and Plancherel for the homogeneous energy sum in 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



def homOverlap : ℕ := homSymbol_overlap.choose

theorem homOverlap_bound (s : Finset ℤ) (η : Space 10) :
    ∑ j ∈ s, homSymbol j η ^ 2 ≤ (homOverlap : ℝ) :=
  homSymbol_overlap.choose_spec s η

theorem homSymbol_dyad {j : ℤ} {η : Space 10} (h : homSymbol j η ≠ 0) :
    dyad j ≤ 2 * ‖xi η‖ := by
  have hs := (homSymbol_shell h).1
  rw [dyad_sub,show dyad 1 = 2 by norm_num [dyad],div_le_iff₀ two_pos,mul_comm] at hs
  exact hs

theorem weighted_homOverlap (s : Finset ℤ) (η : Space 10) :
    ∑ j ∈ s, dyad j ^ 2 * homSymbol j η ^ 2 ≤ (4 * homOverlap : ℝ) * ‖xi η‖ ^ 2 := by
  calc
    _ ≤ ∑ j ∈ s, (2 * ‖xi η‖) ^ 2 * homSymbol j η ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases eq_or_ne (homSymbol j η) 0 with h|h
      · simp [h]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (dyad_pos j).le (homSymbol_dyad h) 2) (sq_nonneg _)
    _ ≤ (2 * ‖xi η‖) ^ 2 * homOverlap := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (homOverlap_bound s η) (sq_nonneg _)
    _ = _ := by ring

theorem homPart_sq_integral (f : L2 10) (s : Finset ℤ) (w : ℤ → ℝ) :
    ∑ j ∈ s, ENNReal.ofReal (w j ^ 2) * ‖homPart j f‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (∑ j ∈ s, w j ^ 2 * homSymbol j η ^ 2) * ‖(𝓕 f : L2 10) η‖ₑ ^ 2 := by
  have hb (j : ℤ) : ENNReal.ofReal (w j ^ 2) * ‖homPart j f‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (w j ^ 2 * homSymbol j η ^ 2) * ‖(𝓕 f : L2 10) η‖ₑ ^ 2 := by
    rw [homPart_sq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
  simp_rw [hb]
  rw [← lintegral_finsetSum' s (fun j _ ↦ ?_)]
  · refine lintegral_congr fun η ↦ ?_
    rw [← Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((homSymbol_continuous j).measurable.pow_const 2))).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)

theorem homPart_sum (f : L2 10) (s : Finset ℤ) :
    ∑ j ∈ s, ‖homPart j f‖ₑ ^ 2 ≤ (homOverlap : ℝ≥0∞) * ‖f‖ₑ ^ 2 := by
  have he := homPart_sq_integral f s (fun _ ↦ 1)
  simp only [one_pow,one_mul,ENNReal.ofReal_one] at he
  rw [he,← Rd.enorm_fourier_Lp_two f,Rd.enorm_sq_eq_lintegral,
    ← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun η ↦ mul_le_mul_left ?_ _
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (homOverlap_bound s η)

theorem homPart_weighted (h : L2 10) (s : Finset ℤ) :
    ∑ j ∈ s, (ENNReal.ofReal (dyad j) * ‖homPart j h‖ₑ) ^ 2 ≤
      (4 * homOverlap : ℝ≥0∞) * gradientSq h := by
  simp_rw [mul_pow,← ENNReal.ofReal_pow (dyad_pos _).le]
  rw [homPart_sq_integral,gradientSq,← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun η ↦ ?_
  rw [← mul_assoc]
  refine mul_le_mul_left ?_ _
  simpa only [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 4 * homOverlap),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]
    using ENNReal.ofReal_le_ofReal (weighted_homOverlap s η)

theorem bandEnergy_total (h k : L2 10) :
    ∑' j, bandEnergy h k j ≤
      (4 * homOverlap : ℝ≥0∞) * gradientSq h + (homOverlap : ℝ≥0∞) * ‖k‖ₑ ^ 2 := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  simp only [bandEnergy,Finset.sum_add_distrib]
  exact add_le_add (homPart_weighted h s) (homPart_sum k s)

theorem bandEnergy_finite {h : L2 10} (hh : MemHs 1 h) (k : L2 10) :
    ∑' j, bandEnergy h k j ≠ ⊤ := by
  have he := gradientSq_ne_top hh
  exact ne_top_of_le_ne_top (by finiteness) (bandEnergy_total h k)

end Strauss.Ten
