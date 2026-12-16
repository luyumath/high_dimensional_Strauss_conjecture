-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified from TauCeti bc7cb2e1 (Apache-2.0) for the 4.36 subset.
-- Fourier/L2Multiplier/Basic.lean L124–139, L625–706 and PDE/Wave/Propagator.lean
-- L107–110, L302–304, L621–629. Adjusted imports and explicit L² inputs. Unfold via public equations.
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.Propagator
import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Norm

public section
noncomputable section

open scoped ENNReal FourierTransform ComplexInnerProductSpace SchwartzMap InnerProduct Topology
  Convolution
open FourierTransform ContinuousLinearMap Filter

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- The Fourier transform on `L²` commutes with real scalars. -/
@[simp]
theorem fourier_real_smul (r : ℝ) (f : Lp F 2 (volume : Measure E)) : 𝓕 (r • f) = r • 𝓕 f := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), FourierTransform.fourier_smul,
    ← RCLike.real_smul_eq_coe_smul]

/-- The `L²` distance between a difference quotient of `s ↦ T_{m s} f` and `T_{m'} h`, computed on
the Fourier side. -/
private theorem norm_slope_fourierMultiplierCLM_toLp_sub {m : ℝ → E → ℂ}
    (hm : ∀ s, MemLp (m s) ∞ volume) {m' : E → ℂ} (hm' : MemLp m' ∞ volume) (t s : ℝ)
    (f h : Lp F 2 (volume : Measure E)) :
    ‖slope (fun s ↦ fourierMultiplierCLM F ((hm s).toLp (m s)) f) t s -
        fourierMultiplierCLM F (hm'.toLp m') h‖ =
      (eLpNorm (fun ξ ↦ ((s - t)⁻¹ • (m s ξ - m t ξ)) • (𝓕 f : Lp F 2 (volume : Measure E)) ξ -
        m' ξ • (𝓕 h : Lp F 2 (volume : Measure E)) ξ) 2 volume).toReal := by
  rw [← norm_fourier_eq, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  rw [slope_def_module, FourierTransform.fourier_sub, fourier_real_smul,
    FourierTransform.fourier_sub]
  set A := 𝓕 (fourierMultiplierCLM F ((hm s).toLp (m s)) f)
  set B := 𝓕 (fourierMultiplierCLM F ((hm t).toLp (m t)) f)
  set D := 𝓕 (fourierMultiplierCLM F (hm'.toLp m') h)
  filter_upwards [Lp.coeFn_sub ((s - t)⁻¹ • (A - B)) D, Lp.coeFn_smul (s - t)⁻¹ (A - B),
    Lp.coeFn_sub A B, coeFn_fourier_fourierMultiplierCLM_toLp f (hm s),
    coeFn_fourier_fourierMultiplierCLM_toLp f (hm t),
    coeFn_fourier_fourierMultiplierCLM_toLp h hm'] with ξ h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, Pi.sub_apply, h₂, Pi.smul_apply, h₃, Pi.sub_apply, h₄, h₅, h₆]
  simp only [sub_smul, smul_sub, smul_assoc]

/-- **Differentiating a family of Fourier multipliers.** Let `m s` be bounded symbols depending
on a real parameter `s`, and let `f, h ∈ L²` with `𝓕 h = a • 𝓕 f`. If, at almost every
frequency, the symbol `s ↦ m s ξ` has derivative `a ξ * m' ξ` at `t`, and its increments satisfy
`‖m s ξ - m t ξ‖ ≤ C ‖a ξ‖ |s - t|` almost everywhere for `s` near `t`, then `s ↦ T_{m s} f` has
derivative `T_{m'} h` at `t` in `L²`. -/
theorem hasDerivAt_fourierMultiplierCLM_toLp_apply {m : ℝ → E → ℂ}
    (hm : ∀ s, MemLp (m s) ∞ volume) {m' : E → ℂ} (hm' : MemLp m' ∞ volume) {a : E → ℂ}
    {C : ℝ} {t : ℝ} {f h : Lp F 2 (volume : Measure E)}
    (hh : (𝓕 h : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      fun ξ ↦ a ξ • (𝓕 f : Lp F 2 (volume : Measure E)) ξ)
    (hderiv : ∀ᵐ ξ ∂volume, HasDerivAt (fun s ↦ m s ξ) (a ξ * m' ξ) t)
    (hbound : ∀ᶠ s in 𝓝[≠] t, ∀ᵐ ξ ∂volume, ‖m s ξ - m t ξ‖ ≤ C * ‖a ξ‖ * |s - t|) :
    HasDerivAt (fun s ↦ fourierMultiplierCLM F ((hm s).toLp (m s)) f)
      (fourierMultiplierCLM F (hm'.toLp m') h) t := by
  set Ff : E → F := ⇑(𝓕 f : Lp F 2 (volume : Measure E))
  set Fh : E → F := ⇑(𝓕 h : Lp F 2 (volume : Measure E))
  -- The Fourier transforms of the difference quotients, as genuine functions.
  set q : ℝ → E → F := fun s ξ ↦ ((s - t)⁻¹ • (m s ξ - m t ξ)) • Ff ξ
  have hq : ∀ s, ‖slope (fun s ↦ fourierMultiplierCLM F ((hm s).toLp (m s)) f) t s -
      fourierMultiplierCLM F (hm'.toLp m') h‖ =
        (eLpNorm (q s - fun ξ ↦ m' ξ • Fh ξ) 2 volume).toReal := fun s ↦
    norm_slope_fourierMultiplierCLM_toLp_sub hm hm' t s f h
  -- `m'` is bounded by its `L^∞` norm `K`.
  set K := ‖hm'.toLp m'‖
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_norm_sub_tendsto_zero]
  simp only [hq]
  rw [← ENNReal.toReal_zero]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ?_
  refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto (by norm_num) (Eventually.of_forall fun s ↦ ?_)
    (Lp.memLp (𝓕 h)) (C := (C + K).toNNReal) ?_ ?_
  · have h₁ := (hm s).aestronglyMeasurable
    have h₂ := (hm t).aestronglyMeasurable
    simp only [q, Ff]
    fun_prop
  · filter_upwards [hbound, self_mem_nhdsWithin] with s hs hst
    filter_upwards [hh, hs, hm'.coeFn_toLp, Lp.ae_norm_le_norm_top (hm'.toLp m')]
      with ξ hξ hsξ hm'ξ hKξ
    -- Turn the increment bound into a bound on the difference quotient.
    have hslope : ‖(s - t)⁻¹ • (m s ξ - m t ξ)‖ ≤ C * ‖a ξ‖ := by
      rw [norm_smul, norm_inv, Real.norm_eq_abs,
        inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hst))]
      exact hsξ.trans_eq (mul_comm _ _)
    have h₁ : ‖q s ξ‖ ≤ C * ‖Fh ξ‖ := calc
      ‖q s ξ‖ = ‖(s - t)⁻¹ • (m s ξ - m t ξ)‖ * ‖Ff ξ‖ := norm_smul _ _
      _ ≤ C * ‖a ξ‖ * ‖Ff ξ‖ := by gcongr
      _ = C * ‖Fh ξ‖ := by rw [hξ, norm_smul, mul_assoc]
    have h₂ : ‖m' ξ • Fh ξ‖ ≤ K * ‖Fh ξ‖ := by
      rw [norm_smul, ← hm'ξ]
      gcongr
    rw [ENNReal.ofNNReal_toNNReal, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul' (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      ((norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_mul _ _ _).symm))
  · filter_upwards [hh, hderiv] with ξ hξ hξ'
    have := (hξ'.tendsto_slope).smul_const (Ff ξ)
    simp only [slope_def_module] at this
    rw [hξ, smul_smul, mul_comm]
    exact this

end MeasureTheory.Lp

open scoped FourierTransform Laplacian SchwartzMap Topology ENNReal ComplexInnerProductSpace
open MeasureTheory Filter Real

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The derivative of `D⁻¹ sin(tD) g`**: `∂ₜ (D⁻¹ sin(tD) g) = cos(tD) g` in `L²`, for every
`g ∈ L²`. -/
theorem hasDerivAt_waveSinPropagator_apply (g : Lp F 2 (volume : Measure E)) (t : ℝ) :
    HasDerivAt (fun s ↦ waveSinPropagator F s g) (waveCosPropagator F t g) t := by
  simp only [waveSinPropagator_def, waveCosPropagator_def]
  refine Lp.hasDerivAt_fourierMultiplierCLM_toLp_apply (f := g) (h := g) (t := t)
    memLp_waveSinSymbol
    (memLp_waveCosSymbol t) (a := fun _ ↦ 1) (C := 1) (by simp)
    (Eventually.of_forall fun ξ ↦ by simpa using hasDerivAt_waveSinSymbol t ξ)
    (Eventually.of_forall fun s ↦ Eventually.of_forall fun ξ ↦ by
      simpa using norm_waveSinSymbol_sub_le s t ξ)

end TauCeti
