module

public import Strauss.Ten.BandSymbol
public import Strauss.Ten.LpEmbed

/-! The same annular multiplier Qⱼ on Schwartz space and all finite Lʳ spaces. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]

def qLp (hr : r ≠ ⊤) (j : ℤ) : SpatialLp 10 r →L[ℂ] SpatialLp 10 r :=
  Rd.convLp hr (qKernel j).integrable

def qCost : ℝ := (eLpNorm qBase 1 volume).toReal

theorem qCost_nonneg : 0 ≤ qCost := ENNReal.toReal_nonneg

theorem qLp_bound (hr : r ≠ ⊤) (j : ℤ) (f : SpatialLp 10 r) :
    ‖qLp hr j f‖ ≤ qCost * ‖f‖ := by
  unfold qCost
  rw [← qKernel_L1 j]
  exact Rd.norm_convLp_le hr (qKernel j).integrable f

theorem qLp_distribution (hr : r ≠ ⊤) (j : ℤ) (f : SpatialLp 10 r) :
    TemperedDistribution.fourierMultiplierCLM ℂ (qSymbol j) (f : 𝓢'(Space 10, ℂ)) =
      (qLp hr j f : 𝓢'(Space 10, ℂ)) :=
  Rd.fourierMultiplierCLM_fourier_toLp_eq_conv hr (qKernel j) f

theorem qLp_reproduce (hr : r ≠ ⊤) {j : ℤ} {f : SpatialLp 10 r}
    (hf : InBand j (f : 𝓢'(Space 10, ℂ))) : qLp hr j f = f := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← qLp_distribution,q_reproduce hf]

theorem qLp_consistent (hp : p ≠ ⊤) (hr : r ≠ ⊤) (j : ℤ)
    {f : SpatialLp 10 p} {g : SpatialLp 10 r} (h : f =ᵐ[volume] g) :
    qLp hp j f =ᵐ[volume] qLp hr j g := by
  apply ae_eq_of_distrib_eq
  rw [← qLp_distribution,← qLp_distribution,Rd.toTemperedDistribution_eq_of_ae_eq h]

theorem qLp_fourier (j : ℤ) (f : L2 10) :
    𝓕 (qLp ENNReal.ofNat_ne_top j f) =ᵐ[volume] fun η ↦ qSymbol j η * 𝓕 f η := by
  simpa only [qLp,qSymbol,SchwartzMap.fourier_coe] using Rd.fourier_convLp (qKernel j).integrable f

def qSmooth (j : ℤ) : 𝓢(Space 10, ℂ) →L[ℂ] 𝓢(Space 10, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (qSymbol j)

theorem qSmooth_fourier (j : ℤ) (f : 𝓢(Space 10, ℂ)) (η : Space 10) :
    𝓕 (qSmooth j f) η = qSymbol j η * 𝓕 f η := by
  rw [qSmooth,SchwartzMap.fourierMultiplierCLM_apply,fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (qSymbol j).hasTemperateGrowth,smul_eq_mul]

theorem qSmooth_support (j : ℤ) (f : 𝓢(Space 10, ℂ)) :
    tsupport (⇑(𝓕 (qSmooth j f) : 𝓢(Space 10, ℂ))) ⊆ shell j 2 := by
  rw [show ⇑(𝓕 (qSmooth j f) : 𝓢(Space 10, ℂ)) =
    ⇑(qSymbol j) * ⇑(𝓕 f : 𝓢(Space 10, ℂ)) from funext (qSmooth_fourier j f)]
  exact tsupport_mul_subset_left.trans (qSymbol_support j)

theorem qLp_smooth (hr : r ≠ ⊤) (j : ℤ) (f : 𝓢(Space 10, ℂ)) :
    qLp hr j (f.toLp r) = (qSmooth j f).toLp r := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← qLp_distribution,Lp.toTemperedDistribution_toLp_eq,Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (qSymbol j).hasTemperateGrowth f

end Strauss.Ten
