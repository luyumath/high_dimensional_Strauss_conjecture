-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified from TauCeti bc7cb2e1 for the 4.36 wave subset.
-- PDE/Wave/Propagator.lean L636–666 and PDE/Wave/StrongSolution.lean L74–123.
-- Imports split across compatibility modules. Use the public propagator equations.
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.SinDerivative
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.LaplacianAction
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Calculus.ParametricPrimitive
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TemperedDistribution.Integral

public section
noncomputable section

open scoped FourierTransform Laplacian SchwartzMap Topology ENNReal ComplexInnerProductSpace
open MeasureTheory Filter Real

namespace TauCeti
open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The derivative of `cos(tD) f`**: if the distributional Laplacian of `f ∈ L²` is the `L²`
function `h`, then `∂ₜ (cos(tD) f) = D⁻¹ sin(tD) h` in `L²`. -/
theorem hasDerivAt_waveCosPropagator_apply {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) (t : ℝ) :
    HasDerivAt (fun s ↦ waveCosPropagator F s f) (waveSinPropagator F t h) t := by
  simp only [waveCosPropagator_def,waveSinPropagator_def]
  refine Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply (f := f) (h := h) (t := t)
    memLp_waveCosSymbol
    (memLp_waveSinSymbol t) (a := fun ξ ↦ (laplacianSymbol ξ : ℂ)) (C := 2 * |t| + 1)
    ((Lp.laplacian_toTemperedDistribution_eq_iff f h).1 hfh)
    (Eventually.of_forall fun ξ ↦ hasDerivAt_waveCosSymbol t ξ) ?_
  filter_upwards [nhdsWithin_le_nhds (continuous_abs.continuousAt.eventually_lt
    continuousAt_const (lt_add_one |t|))] with s hs
  refine Eventually.of_forall fun ξ ↦ (norm_waveCosSymbol_sub_le s t ξ).trans ?_
  have : |s| + |t| ≤ 2 * |t| + 1 := by linarith
  calc ‖(laplacianSymbol ξ : ℂ)‖ * (|s| + |t|) * |s - t|
      ≤ ‖(laplacianSymbol ξ : ℂ)‖ * (2 * |t| + 1) * |s - t| := by gcongr
    _ = (2 * |t| + 1) * ‖(laplacianSymbol ξ : ℂ)‖ * |s - t| := by ring

/-- `cos(tD)` commutes with `Δ`: if `Δ f = h` with `h ∈ L²`, then `Δ (cos(tD) f) = cos(tD) h`. -/
theorem laplacian_waveCosPropagator_apply {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) (t : ℝ) :
    Δ ((waveCosPropagator F t f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (waveCosPropagator F t h : 𝓢'(E, F)) := by
  rw [waveCosPropagator_def]
  exact Lp.laplacian_fourierMultiplierCLM_apply _ hfh

/-- `D⁻¹ sin(tD)` commutes with `Δ`: if `Δ f = h` with `h ∈ L²`, then
`Δ (D⁻¹ sin(tD) f) = D⁻¹ sin(tD) h`. -/
theorem laplacian_waveSinPropagator_apply {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) (t : ℝ) :
    Δ ((waveSinPropagator F t f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (waveSinPropagator F t h : 𝓢'(E, F)) := by
  rw [waveSinPropagator_def]
  exact Lp.laplacian_fourierMultiplierCLM_apply _ hfh

variable {G H : ℝ → Lp F 2 (volume : Measure E)}


/-- **The time derivative of the Duhamel integral.** For continuous `G : ℝ → L²`, the map
`t ↦ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds` has derivative `∫₀ᵗ cos ((t - s)D) G(s) ds` in `L²`. -/
theorem hasDerivAt_integral_waveSinPropagator_sub (hG : Continuous G) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s))
      (∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s)) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun x s ↦ waveSinPropagator F (x - s) (G s))
    (f' := fun x s ↦ waveCosPropagator F (x - s) (G s)) (c := id) (x₀ := t) 0
    (continuous_waveSinPropagator_sub_prod hG)
    (fun x s ↦ by
      simpa [Function.comp_def] using (hasDerivAt_waveSinPropagator_apply (G s) (x - s)).scomp x
        ((hasDerivAt_id x).sub_const s))
    (continuous_waveCosPropagator_sub_prod hG)
    (hasDerivAt_id t)
  simpa using h

/-- **The time derivative of the velocity integral.** For continuous `G, H : ℝ → L²` with
`Δ G(s) = H(s)` at every time, the map `t ↦ ∫₀ᵗ cos ((t - s)D) G(s) ds` has derivative
`G(t) + ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds` in `L²`. -/
theorem hasDerivAt_integral_waveCosPropagator_sub (hG : Continuous G) (hH : Continuous H)
    (hGH : ∀ s, Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) (t : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, waveCosPropagator F (t - s) (G s))
      (G t + ∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (H s)) t := by
  have h := intervalIntegral.hasDerivAt_parametric_primitive_comp
    (f := fun x s ↦ waveCosPropagator F (x - s) (G s))
    (f' := fun x s ↦ waveSinPropagator F (x - s) (H s)) (c := id) (x₀ := t) 0
    (continuous_waveCosPropagator_sub_prod hG)
    (fun x s ↦ by
      simpa [Function.comp_def] using
        (hasDerivAt_waveCosPropagator_apply (hGH s) (x - s)).scomp x
        ((hasDerivAt_id x).sub_const s))
    (continuous_waveSinPropagator_sub_prod hH)
    (hasDerivAt_id t)
  simpa using h

/-- **The Laplacian of the Duhamel integral.** If `G` and `H` are integrable between `0` and `t`
and `Δ G(s) = H(s)` for almost every `s` between them, then
`Δ ∫₀ᵗ D⁻¹ sin ((t - s)D) G(s) ds = ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`. -/
theorem laplacian_integral_waveSinPropagator_sub {t : ℝ} (hG : IntervalIntegrable G volume 0 t)
    (hH : IntervalIntegrable H volume 0 t)
    (hGH : ∀ᵐ s, s ∈ Ι 0 t → Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) :
    Δ ((∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (G s) : Lp F 2 (volume : Measure E)) :
      𝓢'(E, F)) =
      ((∫ s in (0 : ℝ)..t, waveSinPropagator F (t - s) (H s) : Lp F 2 (volume : Measure E)) :
        𝓢'(E, F)) :=
  Lp.laplacian_toTemperedDistribution_intervalIntegral hG.waveSinPropagator_sub_apply
    hH.waveSinPropagator_sub_apply (hGH.mono fun _ hs hst ↦ laplacian_waveSinPropagator_apply
      (hs hst) _)

end TauCeti
