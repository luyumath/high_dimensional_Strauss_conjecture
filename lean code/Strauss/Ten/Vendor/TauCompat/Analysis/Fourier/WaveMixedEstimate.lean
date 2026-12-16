-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e1eadb2c76f818a520eb6957b25df51b1f for Lean 4.36.0.
-- MeasureTheory/Function/Lp/MixedNorm:116-135,281-290. Analysis/PDE/Wave/MixedNorm:196-201,285-307,319-331,656-677.
-- Adjusted imports, namespace and visibility. Exposed the scalar phase identity separately.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.Propagator
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.MixedNorm
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Integral.Functional

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

variable {β X 𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {mβ : MeasurableSpace β} {ρ : Measure β} {mX : MeasurableSpace X} {μ : Measure X}

/-! ### Minkowski's inequality -/

section Elementary

variable {F : Type*} [NormedAddCommGroup F] {p q r : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Minkowski's inequality for mixed norms.** For `1 ≤ q` and `1 ≤ r`, the `L^q_b L^r_x` mixed
norm of the sum of two almost everywhere strongly measurable families of `Lᵖ` functions is at most
the sum of their mixed norms. -/
theorem eLpNorm_eLpNorm_add_le {u v : β → Lp F p μ} (hu : AEStronglyMeasurable u ρ)
    (hv : AEStronglyMeasurable v ρ) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    eLpNorm (fun b ↦ eLpNorm (u b + v b) r μ) q ρ ≤
      eLpNorm (fun b ↦ eLpNorm (u b) r μ) q ρ + eLpNorm (fun b ↦ eLpNorm (v b) r μ) q ρ :=
  calc _ ≤ eLpNorm (fun b ↦ eLpNorm (u b) r μ + eLpNorm (v b) r μ) q ρ :=
        eLpNorm_mono_eNorm ((hu.add hv).aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable
          fun b ↦ by
            simp only [eNorm_eq_self, Pi.add_apply]
            rw [eLpNorm_congr_ae (Lp.coeFn_add _ _)]
            exact eLpNorm_add_le hr
    _ ≤ _ := eLpNorm_add_le hq

end Elementary

/-! ### Reflection of the parameter -/

/-- Reflecting the parameter, `b ↦ -b`, preserves mixed norms when the measure `ρ` is invariant
under negation, as Lebesgue measure on the time line is. -/
theorem AEStronglyMeasurable.eLpNorm_eLpNorm_comp_neg [InvolutiveNeg β] [MeasurableNeg β]
    [ρ.IsNegInvariant] {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {Φ : β → Lp F p μ} (hΦ : AEStronglyMeasurable Φ ρ) {q r : ℝ≥0∞} :
    eLpNorm (fun b ↦ eLpNorm (Φ (-b)) r μ) q ρ = eLpNorm (fun b ↦ eLpNorm (Φ b) r μ) q ρ :=
  eLpNorm_comp_measurePreserving (g := fun b ↦ eLpNorm (Φ b) r μ)
    (hΦ.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable (Measure.measurePreserving_neg ρ)

end MeasureTheory

open MeasureTheory ContinuousLinearMap
namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem halfWave_phase_sub (τ : ℝ) (ξ : E) : phaseSymbol sqrtNegLaplacianSymbol τ ξ - phaseSymbol sqrtNegLaplacianSymbol (-τ) ξ =
      2 * Complex.I * Real.sin (τ * sqrtNegLaplacianSymbol ξ) := by
    rw [phaseSymbol_apply, phaseSymbol_apply, Complex.exp_mul_I, Complex.exp_mul_I]
    push_cast
    rw [neg_mul, Complex.cos_neg, Complex.sin_neg]
    ring

/-- A mixed norm controlled pointwise by `a (‖u(t)‖_r + ‖u(-t)‖_r)` is at most `2 a` times the
mixed norm of `u`, since reflecting time preserves the latter. -/
theorem eLpNorm_eLpNorm_le_mul_two_mul {w u : ℝ → Lp ℂ 2 (volume : Measure E)}
    (hw : AEStronglyMeasurable w) (hu : AEStronglyMeasurable u) {q r a : ℝ≥0∞} (hq : 1 ≤ q)
    (h : ∀ t, eLpNorm (w t) r volume ≤
      a * (eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume)) :
    eLpNorm (fun t ↦ eLpNorm (w t) r volume) q volume ≤
      a * 2 * eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume := by
  have hU := (hu.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable
  have hUn : AEStronglyMeasurable (fun t ↦ eLpNorm (u (-t)) r volume) :=
    hU.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  calc _ ≤ eLpNorm (fun t ↦ a * (eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume)) q volume :=
        eLpNorm_mono_eNorm (hw.aemeasurable_eLpNorm_Lp .rfl r).aestronglyMeasurable fun t ↦ by
          simpa only [eNorm_eq_self] using h t
    _ = a * eLpNorm (fun t ↦ eLpNorm (u t) r volume + eLpNorm (u (-t)) r volume) q volume :=
        eLpNorm_const_mul_ennreal (hU.add hUn)
    _ ≤ a * (eLpNorm (fun t ↦ eLpNorm (u t) r volume) q volume +
          eLpNorm (fun t ↦ eLpNorm (u (-t)) r volume) q volume) := by
        gcongr
        exact eLpNorm_add_le hq
    _ = _ := by
        rw [hu.eLpNorm_eLpNorm_comp_neg]
        ring

/-- Pointwise in time, `cos(τD) = (W₊(τ) + W₊(-τ)) / 2` bounds `‖cos(τD) f‖_r` by the half-wave
norms at `±τ`. -/
theorem eLpNorm_waveCosPropagator_le_halfWavePropagator (r : ℝ≥0∞) (τ : ℝ)
    (f : Lp ℂ 2 (volume : Measure E)) :
    eLpNorm (waveCosPropagator ℂ τ f) r volume ≤ 2⁻¹ * ENNReal.LpAddConst r *
      (eLpNorm (halfWavePropagator ℂ τ f) r volume +
        eLpNorm (halfWavePropagator ℂ (-τ) f) r volume) := by
  rw [waveCosPropagator_eq_halfWavePropagator, smul_apply,
    eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, add_apply,
    eLpNorm_congr_ae (Lp.coeFn_add _ _), mul_assoc]
  gcongr
  · simp [← ofReal_norm]
  · exact eLpNorm_add_le' r

/-- Let `1 ≤ q` and `1 ≤ r`. If `‖cos(tD) f‖_{L^q_t L^r_x} ≤ C₁ A` and
`‖D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ C₂ B`, then the free solution satisfies
`‖cos(tD) f + D⁻¹ sin(tD) g‖_{L^q_t L^r_x} ≤ (C₁ + C₂) (A + B)`, by Minkowski's inequality
`MeasureTheory.eLpNorm_eLpNorm_add_le`. -/
theorem eLpNorm_eLpNorm_waveCosPropagator_add_waveSinPropagator_le_of_one_le {q r : ℝ≥0∞}
    (hq : 1 ≤ q) (hr : 1 ≤ r) {f g : Lp F 2 (volume : Measure E)} {C₁ C₂ : ℝ≥0} {A B : ℝ≥0∞}
    (hf : eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f) r volume) q volume ≤ C₁ * A)
    (hg : eLpNorm (fun t ↦ eLpNorm (waveSinPropagator F t g) r volume) q volume ≤ C₂ * B) :
    eLpNorm (fun t ↦ eLpNorm (waveCosPropagator F t f + waveSinPropagator F t g) r volume) q
      volume ≤ ((C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * (A + B) := by
  grw [eLpNorm_eLpNorm_add_le (continuous_waveCosPropagator_apply f).aestronglyMeasurable
    (continuous_waveSinPropagator_apply g).aestronglyMeasurable hq hr, hf, hg, ENNReal.coe_add,
    add_mul, mul_add, mul_add]
  gcongr
  · exact le_self_add
  · exact le_add_self

end TauCeti
