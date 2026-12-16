module

public import Strauss.Ten.Dyadic
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.LpSeminorm.LintegralTwo
public import Strauss.Ten.Vendor.FunctionSpaces.Rd.Sobolev.SobolevScale

/-! Section 5.1. Plancherel on the actual inhomogeneous blocks with ξ = 2πη. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

/-- L² realization of the manuscript's inhomogeneous projection. -/
def blockTwo (j : ℕ) (f : L2 n) : L2 n :=
  𝓕⁻ (applySymbol (piece j) (contDiff_piece j).continuous 1 (abs_piece_le_one j) (𝓕 f))

theorem fourier_blockTwo (j : ℕ) (f : L2 n) :
    (𝓕 (blockTwo j f) : L2 n) =ᵐ[volume] fun η ↦ (piece j η : ℂ) * (𝓕 f : L2 n) η := by
  rw [blockTwo, fourier_fourierInv_eq]
  simp_rw [← Complex.real_smul]
  exact (symbol_memLp (piece j) (contDiff_piece j).continuous 1
    (abs_piece_le_one j) (𝓕 f)).coeFn_toLp

theorem enorm_blockTwo_sq (j : ℕ) (f : L2 n) :
    ‖blockTwo j f‖ₑ ^ 2 = ∫⁻ η, ENNReal.ofReal (piece j η ^ 2) * ‖(𝓕 f : L2 n) η‖ₑ ^ 2 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (Rd.enorm_sq_eq_lintegral_of_fourier_ae_eq (w := fun η ↦ (piece j η : ℂ))
      (g := f) (h := blockTwo j f) (fourier_blockTwo j f))

section Sobolev
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Squared Sobolev norm on the L² realization, allowing infinity. -/
def eHsSq (σ : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal (weight σ η ^ 2) * ‖(𝓕 f : Lp ℂ 2 (volume : Measure V)) η‖ₑ ^ 2

theorem eHsSq_lt_top_iff (σ : ℝ) (f : Lp ℂ 2 (volume : Measure V)) :
    eHsSq σ f < ⊤ ↔ MemHs σ f := by
  have hm : AEStronglyMeasurable
      (fun η ↦ (weight σ η : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure V)) η) volume :=
    (Complex.continuous_ofReal.comp (continuous_weight σ)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable _)
  rw [MemHs, hm.memLp_two_iff_lintegral_enorm_sq_lt_top, eHsSq]
  simp_rw [eNorm_mul, mul_pow, ← ofReal_norm (↑(weight σ _) : ℂ),
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Sobolev

/-- Squared B^σ_{2,2} norm on L². -/
def eBesovTwoSq (σ : ℝ) (f : L2 n) : ℝ≥0∞ :=
  ∑' j : ℕ, ENNReal.ofReal (dyadic σ j ^ 2) * ‖blockTwo j f‖ₑ ^ 2

theorem eBesovTwoSq_eq_lintegral (σ : ℝ) (f : L2 n) :
    eBesovTwoSq σ f =
      ∫⁻ η, ENNReal.ofReal (∑' j : ℕ, dyadic σ j ^ 2 * piece j η ^ 2) *
        ‖(𝓕 f : L2 n) η‖ₑ ^ 2 := by
  have hb (j : ℕ) : ENNReal.ofReal (dyadic σ j ^ 2) * ‖blockTwo j f‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (dyadic σ j ^ 2 * piece j η ^ 2) * ‖(𝓕 f : L2 n) η‖ₑ ^ 2 := by
    rw [enorm_blockTwo_sq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  simp only [eBesovTwoSq, hb]
  rw [← lintegral_tsum fun j ↦ ?_]
  · refine lintegral_congr fun η ↦ ?_
    rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (summable_piece_sq σ η)]
  · exact (ENNReal.measurable_ofReal.comp (measurable_const.mul
      ((contDiff_piece j).continuous.measurable.pow_const 2))).aemeasurable.mul
        ((Lp.aestronglyMeasurable _).eNorm.pow_const 2)

theorem besovTwo_compare (σ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ f : L2 n,
      ENNReal.ofReal c * eHsSq σ f ≤ eBesovTwoSq σ f ∧
      eBesovTwoSq σ f ≤ ENNReal.ofReal C * eHsSq σ f := by
  obtain ⟨c, C, hc, hC, hm⟩ := weighted_partition (n := n) σ
  refine ⟨c, C, hc, hC, fun f ↦ ?_⟩
  rw [eBesovTwoSq_eq_lintegral, eHsSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [dyadic_sq]
  constructor
  · refine lintegral_mono fun η ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hm η).1) _
  · refine lintegral_mono fun η ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hm η).2) _

theorem eBesovTwoSq_lt_top_iff (σ : ℝ) (f : L2 n) :
    eBesovTwoSq σ f < ⊤ ↔ MemHs σ f := by
  obtain ⟨c, C, hc, _, hm⟩ := besovTwo_compare (n := n) σ
  rw [← eHsSq_lt_top_iff]
  constructor
  · intro h
    exact ENNReal.lt_top_of_mul_ne_top_right ((hm f).1.trans_lt h).ne
      (ENNReal.ofReal_ne_zero_iff.mpr hc)
  · intro h
    exact (hm f).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)
end Strauss.Ten
