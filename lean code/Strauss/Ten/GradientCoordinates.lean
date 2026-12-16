module

public import Strauss.Ten.GradientValue

/-! Identification with the sum of squared Sobolev norms of the distributional partial derivatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped LineDeriv

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ} {h k g : L2 n} {F : ℝ → L2 n}

theorem high_mem_one (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) : MemHs 1 h :=
  (memHs_iff zero_le_one h).mpr (TemperedDistribution.MemSobolev.mono
    (le_add_of_nonneg_left hσ) ((memHs_iff (add_nonneg hσ zero_le_one) h).mp hh))

theorem weighted_mem_one (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) :
    MemHs 1 (weightedData σ h) := by
  apply (hsValue_of_ae (z := hsValue (σ+1) h) (σ := 1) (f := weightedData σ h) ?_).1
  rw [weightedData,fourier_fourierInv_eq]
  filter_upwards [hsValue_ae hh,hsValue_ae (memHs_lower hσ hh)] with η ha hb
  rw [ha,hb,weight_add,Complex.ofReal_mul,mul_comm (weight σ η : ℂ),mul_assoc]

theorem weighted_partial (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) (v : Space n) :
    MemHs σ (hOneDeriv (high_mem_one hσ hh) v) ∧
    hsValue σ (hOneDeriv (high_mem_one hσ hh) v) =
      𝓕 (hOneDeriv (weighted_mem_one hσ hh) v) := by
  apply hsValue_of_ae
  filter_upwards [hOneDeriv_fourier (weighted_mem_one hσ hh) v,
    hOneDeriv_fourier (high_mem_one hσ hh) v,hsValue_ae (memHs_lower hσ hh)] with η ha hb hc
  rw [ha,hb,weightedData,fourier_fourierInv_eq,hc,mul_left_comm]

theorem gradValue_sq (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h) :
    ‖gradValue σ h‖ₑ ^ 2 = gradientSq (weightedData σ h) := by
  rw [Rd.enorm_sq_eq_lintegral,gradientSq,weightedData,fourier_fourierInv_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [gradValue_ae hh,hsValue_ae (memHs_lower hσ hh)] with η ha hb
  rw [ha,← hb,eNorm_mul,mul_pow,← ofReal_norm (‖xi η‖ : ℂ),
    ← ENNReal.ofReal_pow (norm_nonneg _),Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]

theorem hsGradNorm_sq (hσ : 0 ≤ σ) (hh : MemHs (σ+1) h)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    hsGradNorm σ h ^ 2 = ∑ i, hsNorm σ (hOneDeriv (high_mem_one hσ hh) (b i)) ^ 2 := by
  have he := congrArg ENNReal.toReal
    ((gradValue_sq hσ hh).trans (gradientSq_eq (weighted_mem_one hσ hh) b))
  rw [ENNReal.toReal_pow,toReal_eNorm,ENNReal.toReal_sum (fun _ _ ↦ by finiteness)] at he
  refine he.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨hm,he'⟩ := weighted_partial hσ hh (b i)
  rw [ENNReal.toReal_pow,toReal_eNorm,← hsValue_norm hm,he',Lp.norm_fourier_eq]

end Strauss.Ten
