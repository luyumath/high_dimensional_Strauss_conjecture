module

public import Strauss.Ten.UnitOperator

/-! The physical-frequency integral and the exact convolution kernel of the composed operator. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


theorem integral_xi (g : Space 10 → ℂ) :
    (∫ η, g (xi η)) = (waveFactor : ℂ) * ∫ ξ, g ξ := by
  simpa only [xi,finrank_euclideanSpace_fin,waveFactor,Complex.real_smul] using
    Measure.integral_comp_smul_of_nonneg volume g (2 * Real.pi) (hR := by positivity)

/-- The phase conversion and Jacobian are the same for one and for two cutoffs. -/
theorem inverse_phase (g : Space 10 → ℂ) (v : ℝ) (x : Space 10) :
    𝓕⁻ (fun η ↦ oscillation v ‖xi η‖ * g (xi η)) x =
    (waveFactor : ℂ) * ∫ ξ, Complex.exp (((⟪x,ξ⟫ + v * ‖ξ‖ : ℝ) : ℂ) * Complex.I) * g ξ := by
  rw [Real.fourierInv_eq',← integral_xi]
  refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
  have hx : ⟪x,xi η⟫ = 2 * Real.pi * ⟪η,x⟫ := by
    rw [xi,real_inner_smul_right,real_inner_comm x η]
  dsimp only
  rw [hx,Complex.ofReal_add,add_mul,Complex.exp_add,smul_eq_mul,oscillation]
  exact (mul_assoc _ _ _).symm

variable {χ : Space 10 → ℝ}

theorem IsWaveCut.kernel_eq (hc : IsWaveCut χ) (v : ℝ) (x : Space 10) :
    𝓕⁻ (hc.square.symbol v) x = waveKernel χ v x := by
  have h : ⇑(hc.square.symbol v) =
      fun η ↦ oscillation v ‖xi η‖ * ((χ (xi η)^2 : ℝ) : ℂ) :=
    funext (hc.square.symbol_oscillation v)
  rw [SchwartzMap.fourierInv_coe,h]
  exact inverse_phase (fun ξ ↦ ((χ ξ ^ 2 : ℝ) : ℂ)) v x

theorem IsWaveCut.ttstar_kernel (hc : IsWaveCut χ) (t τ : ℝ) (f : L2 10) :
    hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) f) =ᵐ[volume]
      fun x ↦ ∫ y, waveKernel χ (t-τ) (x-y) * f y := by
  rw [← ContinuousLinearMap.comp_apply,hc.propagator_product]
  simpa only [hc.kernel_eq,smul_eq_mul,IsWaveCut.propagator,IsWaveCut.multiplier] using
    (SchwartzMap.coeFn_fourierMultiplierCLM_toLp (hc.square.symbol (t-τ)) f)

theorem IsWaveCut.ttstar_top (hc : IsWaveCut χ) (t τ : ℝ) {f : L2 10} (hf : Integrable f) :
    eLpNorm (hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) f)) ⊤ volume ≤
      ENNReal.ofReal ((2^4 * kernelControl χ) * ((1 + |t-τ|)^4)⁻¹) * eLpNorm f 1 volume := by
  rw [← ContinuousLinearMap.comp_apply,hc.propagator_product]
  exact SchwartzMap.eLpNorm_fourierMultiplierCLM_toLp_top_le
    (hc.square.symbol (t-τ)) (fun x ↦ by rw [hc.kernel_eq]; exact hc.kernel_decay_inv _ _) hf

end Strauss.Ten
