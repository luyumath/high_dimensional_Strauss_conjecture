module

public import Strauss.Ten.UnitFormula

/-! Strong continuity and the adjoint time integral in Lemma 5.A7. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {χ : Space 10 → ℝ}

theorem IsWaveCut.propagator_phase (hc : IsWaveCut χ) (t : ℝ) (f : L2 10) :
    hc.propagator t f =
      phasePropagator ℂ sqrtNegLaplacianSymbol t (hc.propagator 0 f) := by
  symm
  apply phasePropagator_fourierMultiplierCLM_apply_of_ae_eq
  filter_upwards [hc.coe_multiplier t,hc.coe_multiplier 0] with η ht h₀
  rw [ht,h₀,hc.symbol_apply,hc.symbol_apply,phaseSymbol_zero,one_mul]

theorem IsWaveCut.continuous_propagator (hc : IsWaveCut χ) (f : L2 10) :
    Continuous (fun t ↦ hc.propagator t f) := by
  rw [show (fun t ↦ hc.propagator t f) = _ from funext (fun t ↦ hc.propagator_phase t f)]
  exact continuous_phasePropagator_apply _ _

theorem IsWaveCut.continuous_joint (hc : IsWaveCut χ) :
    Continuous (fun p : ℝ × L2 10 ↦ hc.propagator p.1 p.2) := by
  have he : (fun p : ℝ × L2 10 ↦ hc.propagator p.1 p.2) =
      fun p ↦ phasePropagator ℂ sqrtNegLaplacianSymbol p.1 (hc.propagator 0 p.2) :=
    funext fun p ↦ hc.propagator_phase _ _
  rw [he]
  exact (continuous_phasePropagator_uncurry _).comp
    (continuous_fst.prodMk ((hc.propagator 0).continuous.comp continuous_snd))

variable {μ : Measure ℝ} {G : ℝ → L2 10}

theorem IsWaveCut.integrable_adjoint (hc : IsWaveCut χ) (hG : Integrable G μ) :
    Integrable (fun τ ↦ ContinuousLinearMap.adjoint (hc.propagator τ) (G τ)) μ := by
  have he : (fun τ ↦ ContinuousLinearMap.adjoint (hc.propagator τ) (G τ)) =
      fun τ ↦ phasePropagator ℂ sqrtNegLaplacianSymbol (-τ) (hc.propagator 0 (G τ)) := by
    funext τ
    rw [hc.propagator_adjoint,hc.propagator_phase]
  rw [he]
  exact integrable_phasePropagator_apply _ continuous_neg.aestronglyMeasurable
    ((hc.propagator 0).integrable_comp hG)

def IsWaveCut.adjointIntegral (hc : IsWaveCut χ) (G : ℝ → L2 10) (μ : Measure ℝ) : L2 10 :=
  ∫ τ, ContinuousLinearMap.adjoint (hc.propagator τ) (G τ) ∂μ

theorem IsWaveCut.ttstar_integral (hc : IsWaveCut χ) (hG : Integrable G μ) (t : ℝ) :
    hc.propagator t (hc.adjointIntegral G μ) =
      ∫ τ, hc.propagator t (ContinuousLinearMap.adjoint (hc.propagator τ) (G τ)) ∂μ :=
  ((hc.propagator t).integral_comp_comm (hc.integrable_adjoint hG)).symm

theorem IsWaveCut.integrable_pairing (hc : IsWaveCut χ) (hG : Integrable G μ) (f : L2 10) :
    Integrable (fun t ↦ inner ℂ (hc.propagator t f) (G t)) μ := by
  simpa only [ContinuousLinearMap.adjoint_inner_right] using
    (hc.integrable_adjoint hG).const_inner (𝕜 := ℂ) f

theorem IsWaveCut.adjoint_pairing (hc : IsWaveCut χ) (hG : Integrable G μ) (f : L2 10) :
    inner ℂ f (hc.adjointIntegral G μ) = ∫ t, inner ℂ (hc.propagator t f) (G t) ∂μ := by
  change innerSL ℂ f (∫ τ, ContinuousLinearMap.adjoint (hc.propagator τ) (G τ) ∂μ) = _
  rw [← (innerSL ℂ f).integral_comp_comm (hc.integrable_adjoint hG)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦
    (hc.propagator t).adjoint_inner_right f (G t))

end Strauss.Ten
