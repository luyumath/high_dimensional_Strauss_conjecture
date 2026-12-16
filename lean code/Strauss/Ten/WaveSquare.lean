module

public import Strauss.Ten.WavePair

/-! Absolute convergence of the TT* double integral and the interval-independent square estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {χ : Space 10 → ℝ} {μ : Measure ℝ} {G : ℝ → L2 10}

def IsWaveCut.ttDensity (hc : IsWaveCut χ) (G : ℝ → L2 10) (z : ℝ × ℝ) :=
  inner ℂ (hc.propagator z.1 (ContinuousLinearMap.adjoint (hc.propagator z.2) (G z.2))) (G z.1)

theorem IsWaveCut.ttDensity_integrable (hc : IsWaveCut χ) (hG : Integrable G μ) :
    Integrable (hc.ttDensity G) (μ.prod μ) := by
  let V := fun τ ↦ ContinuousLinearMap.adjoint (hc.propagator τ) (G τ)
  have hV : Integrable V μ := hc.integrable_adjoint hG
  have he : hc.ttDensity G = fun z ↦ inner ℂ (V z.2) (V z.1) := by
    funext z
    exact ((hc.propagator z.1).adjoint_inner_right (V z.2) (G z.1)).symm
  rw [he]
  apply (hV.norm.mul_prod hV.norm).mono'
    (hV.aestronglyMeasurable.comp_snd.inner hV.aestronglyMeasurable.comp_fst)
  exact Eventually.of_forall fun z ↦ (norm_inner_le_norm (V z.2) (V z.1)).trans_eq (mul_comm _ _)

theorem IsWaveCut.ttDensity_inner (hc : IsWaveCut χ) (hG : Integrable G μ) (t : ℝ) :
    (∫ τ, hc.ttDensity G (t,τ) ∂μ) =
      inner ℂ (hc.propagator t (hc.adjointIntegral G μ)) (G t) := by
  have hi := (hc.propagator t).integrable_comp (hc.integrable_adjoint hG)
  rw [hc.ttstar_integral hG,← inner_conj_symm,← integral_inner hi,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun τ ↦ (inner_conj_symm _ _).symm)

theorem IsWaveCut.ttDensity_integral (hc : IsWaveCut χ) [SFinite μ] (hG : Integrable G μ) :
    (∫ z, hc.ttDensity G z ∂μ.prod μ) =
      ∫ t, inner ℂ (hc.propagator t (hc.adjointIntegral G μ)) (G t) ∂μ := by
  rw [integral_prod _ (hc.ttDensity_integrable hG)]
  exact integral_congr_ae (Eventually.of_forall (hc.ttDensity_inner hG))

theorem IsWaveCut.adjoint_square (hc : IsWaveCut χ) [SFinite μ] (hG : Integrable G μ) :
    (‖hc.adjointIntegral G μ‖ : ℂ)^2 = ∫ z, hc.ttDensity G z ∂μ.prod μ := by
  rw [hc.ttDensity_integral hG,← hc.adjoint_pairing hG,inner_self_eq_norm_sq_to_K]
  rfl

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {b q : ℝ≥0∞} [(ENNReal.ofReal p).HolderConjugate b]
  [(eRho0 p h₂ h₃).HolderConjugate q]

theorem IsWaveCut.adjoint_square_bound (hc : IsWaveCut χ) {S : Set ℝ} (hS : MeasurableSet S)
    (hG : IntegrableOn G S volume) :
    ‖hc.adjointIntegral G (volume.restrict S)‖ₑ ^ 2 ≤
      hc.ttCost p h₂ h₃ * waveMixed G b q (volume.restrict S) ^ 2 := by
  have he := congrArg (fun z : ℂ ↦ ‖z‖ₑ) (hc.adjoint_square (μ := volume.restrict S) hG)
  rw [eNorm_pow,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    ofReal_norm,hc.ttDensity_integral hG] at he
  rw [he,sq,← mul_assoc]
  refine (integral_pair_mixed (a := ENNReal.ofReal p) (r := eRho0 p h₂ h₃) (q := q) (b := b)
    (hc.continuous_propagator _).aestronglyMeasurable hG.aestronglyMeasurable).trans ?_
  exact mul_le_mul_left (hc.ttstar_restrict p h₂ h₃ hS hG) _

end Strauss.Ten
