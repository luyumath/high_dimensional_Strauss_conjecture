module

public import Strauss.Ten.WaveBesov

/-! The Hilbert-space model of the angular Hˢ norm, with an inverse for s ≥ 0. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {f : L2 n}

/-- The weighted Fourier representative, extended by zero off Hˢ. -/
def hsValue (σ : ℝ) (f : L2 n) : L2 n := by
  classical
  exact if h : MemHs σ f then hsLift h else 0

theorem hsValue_eq (hf : MemHs σ f) : hsValue σ f = hsLift hf := by
  rw [hsValue,dite_eq_left hf]

theorem hsValue_ae (hf : MemHs σ f) :
    ⇑(hsValue σ f) =ᵐ[volume] fun η ↦ (weight σ η : ℂ) * (𝓕 f : L2 n) η := by
  rw [hsValue_eq hf]
  exact hsLift_ae hf

theorem hsValue_enorm (hf : MemHs σ f) : ‖hsValue σ f‖ₑ = eHsNorm σ f := by
  rw [hsValue_eq hf]
  exact le_antisymm
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp ((hsLift_sq hf).trans (eHsNorm_sq σ f).symm).le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp ((eHsNorm_sq σ f).trans (hsLift_sq hf).symm).le)

theorem negWeight_mem_top (hσ : 0 ≤ σ) :
    MemLp (fun η : Space n ↦ (weight (-σ) η : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp (continuous_weight _)).aestronglyMeasurable 1
    (.of_forall fun η ↦ ?_)
  rw [Complex.norm_real,Real.norm_of_nonneg (weight_pos _ _).le]
  exact (weight_mono (neg_nonpos.mpr hσ) η).trans_eq (weight_zero η)

def hsDown (hσ : 0 ≤ σ) : L2 n →L[ℂ] L2 n :=
  Lp.fourierMultiplierCLM ℂ (MemLp.toLp _ (negWeight_mem_top hσ)) ∘L
    fourierInvCLM ℂ (L2 n)

theorem hsDown_fourier (hσ : 0 ≤ σ) (g : L2 n) :
    ⇑(𝓕 (hsDown hσ g) : L2 n) =ᵐ[volume] fun η ↦ (weight (-σ) η : ℂ) * g η := by
  have he := Lp.coeFn_fourier_fourierMultiplierCLM_toLp (𝓕⁻ g : L2 n) (negWeight_mem_top hσ)
  rw [fourier_fourierInv_eq] at he
  exact he

theorem hsDown_hsValue (hσ : 0 ≤ σ) (hf : MemHs σ f) : hsDown hσ (hsValue σ f) = f := by
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  apply Lp.ext
  filter_upwards [hsDown_fourier hσ (hsValue σ f),hsValue_ae hf] with η he hg
  change (𝓕 (hsDown hσ (hsValue σ f)) : L2 n) η = (𝓕 f : L2 n) η
  rw [he,hg,weight_neg,Complex.ofReal_inv,inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne')]

theorem hsDown_scaled (hσ : 0 ≤ σ) (g : L2 n) :
    ⇑g =ᵐ[volume] fun η ↦ (weight σ η : ℂ) * (𝓕 (hsDown hσ g) : L2 n) η := by
  filter_upwards [hsDown_fourier hσ g] with η he
  rw [he,weight_neg,Complex.ofReal_inv,mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (weight_pos _ _).ne')]

theorem memHs_hsDown (hσ : 0 ≤ σ) (g : L2 n) : MemHs σ (hsDown hσ g) :=
  (Lp.memLp g).ae_eq (hsDown_scaled hσ g)

theorem hsValue_hsDown (hσ : 0 ≤ σ) (g : L2 n) : hsValue σ (hsDown hσ g) = g :=
  Lp.ext ((hsValue_ae (memHs_hsDown hσ g)).trans (hsDown_scaled hσ g).symm)

end Strauss.Ten
