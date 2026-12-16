module

public import Strauss.Ten.UnitKernel
public import Strauss.Free.Vendor.FunctionSpaces.Rd.Sobolev.SobolevTwoLittlewoodPaley
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TemperedDistribution.Lp
public import Strauss.Ten.Vendor.TauCeti.Analysis.Fourier.Continuous

/-! The integral representative of U(t) for arbitrary L² data in manuscript frequency coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


/-- Plancherel transform evaluated in the manuscript's ξ coordinates. -/
def physicalHat (f : L2 10) (ξ : Space 10) : ℂ :=
  𝓕 f ((2 * Real.pi)⁻¹ • ξ)

theorem physicalHat_xi (f : L2 10) (η : Space 10) :
    physicalHat f (xi η) = 𝓕 f η := by
  rw [physicalHat,xi,inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0)]

def unitIntegral (χ : Space 10 → ℝ) (t : ℝ) (f : L2 10) (x : Space 10) : ℂ :=
  (waveFactor : ℂ) * ∫ ξ, Complex.exp (((⟪x,ξ⟫ + t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) *
    ((χ ξ : ℂ) * physicalHat f ξ)

variable {χ : Space 10 → ℝ}

theorem IsWaveCut.integrable_symbol_data (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) :
    Integrable (fun η ↦ hc.symbol t η * 𝓕 f η) volume :=
  ((hc.symbol t).memLp 2 volume).integrable_mul (Lp.memLp (𝓕 f : L2 10))

theorem IsWaveCut.inverse_symbol_data (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) :
    𝓕⁻ (fun η ↦ hc.symbol t η * 𝓕 f η) = unitIntegral χ t f := by
  funext x
  have h := inverse_phase (fun ξ ↦ (χ ξ : ℂ) * physicalHat f ξ) t x
  simpa only [unitIntegral,physicalHat_xi,hc.symbol_oscillation,mul_assoc] using h

theorem IsWaveCut.continuous_unitIntegral (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) :
    Continuous (unitIntegral χ t f) := by
  rw [← hc.inverse_symbol_data]
  exact (hc.integrable_symbol_data t f).continuous_fourierInv

theorem IsWaveCut.propagator_integral (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) :
    hc.propagator t f =ᵐ[volume] unitIntegral χ t f := by
  let g := fun η ↦ hc.symbol t η * 𝓕 f η
  have hg : MemLp g 1 volume := memLp_one_iff_integrable.mpr (hc.integrable_symbol_data t f)
  have he : 𝓕 (hc.propagator t f : 𝓢'(Space 10, ℂ)) =
      (hg.toLp g : 𝓢'(Space 10, ℂ)) := by
    rw [Lp.fourier_toTemperedDistribution_eq]
    exact Rd.toTemperedDistribution_eq_of_ae_eq
      ((hc.propagator_fourier t f).trans hg.coeFn_toLp.symm)
  rw [← hc.inverse_symbol_data]
  exact (Lp.ae_eq_fourierInv_of_fourier_eq he).trans
    (Eventually.of_forall (Real.fourierInv_congr_ae hg.coeFn_toLp))


/-- Absolute convergence before changing from manuscript to Mathlib frequencies. -/
theorem IsWaveCut.unit_integrable (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) (x : Space 10) :
    Integrable (fun ξ ↦ Complex.exp (((⟪x,ξ⟫ + t * ‖ξ‖ : ℝ) : ℂ) * Complex.I) *
      ((χ ξ : ℂ) * physicalHat f ξ)) volume := by
  apply (integrable_comp_smul_iff volume _ (by positivity : 2 * Real.pi ≠ 0)).mp
  let e := fun η : Space 10 ↦ Complex.exp (((⟪x,xi η⟫ : ℝ) : ℂ) * Complex.I)
  have he : Continuous e := by unfold e xi; fun_prop
  have hi : Integrable (fun η ↦ e η * (hc.symbol t η * 𝓕 f η)) volume :=
    (hc.integrable_symbol_data t f).bdd_mul (c := 1) he.aestronglyMeasurable
      (Eventually.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  refine hi.congr (Eventually.of_forall fun η ↦ ?_)
  change e η * _ = Complex.exp (((⟪x,xi η⟫ + t * ‖xi η‖ : ℝ) : ℂ) * Complex.I) *
    ((χ (xi η) : ℂ) * physicalHat f (xi η))
  rw [physicalHat_xi,hc.symbol_oscillation,Complex.ofReal_add,add_mul,Complex.exp_add]
  simp only [e,oscillation,mul_assoc]

end Strauss.Ten
