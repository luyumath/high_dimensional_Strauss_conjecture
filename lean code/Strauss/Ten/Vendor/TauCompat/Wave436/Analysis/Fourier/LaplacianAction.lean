-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified for 4.36 from TauCeti bc7cb2e1, Fourier/Laplacian/Symbol.lean.
-- Selected L320–378 and adjusted imports to the 4.36 symbol and multiplier modules.
public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Strauss.Ten.Vendor.TauCeti.Analysis.Fourier.LaplacianSymbol
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.WaveMultiplier
import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TemperedDistribution.Lp

public section

noncomputable section

open scoped Laplacian SchwartzMap FourierTransform ComplexInnerProductSpace ENNReal
open Real MeasureTheory

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E]
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The Laplacian of an `L²` function on the Fourier side.** For `f, h ∈ L²`, the distributional
Laplacian of `f` is `h` exactly when the Fourier transform of `h` is `-4π² ‖ξ‖²` times that of `f`
almost everywhere. -/
theorem _root_.MeasureTheory.Lp.laplacian_toTemperedDistribution_eq_iff
    (f h : Lp F 2 (volume : Measure E)) :
    Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F)) ↔
      (𝓕 h : Lp F 2 (volume : Measure E)) =ᵐ[volume]
        fun ξ ↦ (laplacianSymbol ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := by
  have hg : (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ)).HasTemperateGrowth := by
    simp only [laplacianSymbol_apply]
    fun_prop
  -- On the Fourier side, `Δ` is multiplication by its symbol.
  have hF : 𝓕 (Δ (f : 𝓢'(E, F))) = TemperedDistribution.smulLeftCLM F
      (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ))
        ((𝓕 f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) := by
    have hsym : (fun ξ : E ↦ ((laplacianSymbol ξ : ℝ) : ℂ)) =
        ((-(2 * π) ^ 2 : ℝ) : ℂ) • fun ξ : E ↦ ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      ext ξ
      simp only [laplacianSymbol_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    -- Move the scalar `-(2π)²` into the symbol of the multiplier, then cancel `𝓕 ∘ 𝓕⁻`.
    rw [TemperedDistribution.laplacian_eq_fourierMultiplierCLM,
      TemperedDistribution.fourierMultiplierCLM_apply, hsym,
      TemperedDistribution.smulLeftCLM_smul (by fun_prop)]
    simp [← Complex.coe_smul, Lp.fourier_toTemperedDistribution_eq]
  have hpair : ∀ φ : 𝓢(E, ℂ), 𝓕 (Δ (f : 𝓢'(E, F))) φ =
      ∫ ξ, φ ξ • (laplacianSymbol ξ : ℂ) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ := fun φ ↦ by
    rw [hF, Lp.smulLeftCLM_toTemperedDistribution_apply hg]
  have hloc : LocallyIntegrable (fun ξ ↦ (laplacianSymbol ξ : ℂ) •
      (𝓕 f : Lp F 2 (volume : Measure E)) ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_smul (by fun_prop)
  rw [← (FourierTransform.fourierEquiv ℂ 𝓢'(E, F)).injective.eq_iff]
  simp only [FourierTransform.fourierEquiv_apply, Lp.fourier_toTemperedDistribution_eq]
  constructor
  · intro heq
    exact Lp.ae_eq_of_toTemperedDistribution_apply_eq _ hloc fun φ ↦ heq ▸ hpair φ
  · intro hae
    ext φ
    rw [hpair, Lp.toTemperedDistribution_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    rw [hξ]

/-- **`L²` Fourier multipliers commute with `Δ`.** If the distributional Laplacian of `f ∈ L²` is
the `L²` function `h`, then the Laplacian of `T_m f` is `T_m h`, for every symbol `m ∈ L^∞`. -/
theorem _root_.MeasureTheory.Lp.laplacian_fourierMultiplierCLM_apply
    (m : Lp ℂ ∞ (volume : Measure E)) {f h : Lp F 2 (volume : Measure E)}
    (hfh : Δ (f : 𝓢'(E, F)) = (h : 𝓢'(E, F))) :
    Δ ((Lp.fourierMultiplierCLM F m f : Lp F 2 (volume : Measure E)) : 𝓢'(E, F)) =
      (Lp.fourierMultiplierCLM F m h : 𝓢'(E, F)) := by
  rw [Lp.laplacian_toTemperedDistribution_eq_iff] at hfh ⊢
  rw [Lp.fourier_fourierMultiplierCLM, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [hfh, Lp.coeFn_lpSMul (r := 2) m (𝓕 f), Lp.coeFn_lpSMul (r := 2) m (𝓕 h)]
    with ξ h₁ h₂ h₃
  rw [h₂, h₃, Pi.smul_apply', Pi.smul_apply', h₁, smul_comm]

end TauCeti
