-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified for co-import with Lean-FunctionSpaces and LintegralTwo on Lean 4.36.0.
-- Based on TauCompat.Analysis.Fourier.WaveMultiplier (5183d2bbfef91dd4f49c5fa57234b2338a101fe8). Adjusted wave imports and renamed the shared L2 lemma.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified from TauCeti bc7cb2e, Analysis/Fourier/L2Multiplier/Basic.lean.
-- Subset for wave multipliers on Lean 4.36.0. Use the corresponding norm_top_le_of_ae_bound name.
-- Original Git blob 568c5e53cd7f4cbbcce2ff88e4462bb82d541f17.
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.L2Multiplier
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

variable (m m₁ m₂ : Lp ℂ ∞ (volume : Measure E)) (f : Lp F 2 (volume : Measure E))

/-- For a bounded symbol given by a function `m`, the Fourier transform of `T_m f` is
`ξ ↦ m ξ • 𝓕 f ξ` almost everywhere. -/
theorem coeFn_fourier_fourierMultiplierCLM_toLp {m : E → ℂ} (hm : MemLp m ∞ volume) :
    𝓕 (fourierMultiplierCLM F (hm.toLp m) f) =ᵐ[volume] fun ξ ↦ m ξ • 𝓕 f ξ := by
  rw [fourier_fourierMultiplierCLM]
  filter_upwards [coeFn_lpSMul (r := 2) (hm.toLp m) (𝓕 f), hm.coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply', h₂]

/-- A symbol given by a function bounded by `C` almost everywhere gives a multiplier of operator
norm at most `C`. -/
theorem norm_fourierMultiplierCLM_toLp_le {g : E → ℂ} (hg : MemLp g ∞ volume) {C : ℝ}
    (h : ∀ᵐ ξ ∂volume, ‖g ξ‖ ≤ C) : ‖fourierMultiplierCLM F (hg.toLp g)‖ ≤ C :=
  -- `volume` on `E` is nonzero, so the bound is attained somewhere and `C ≥ 0`.
  have ⟨_, hξ⟩ := h.exists
  (norm_fourierMultiplierCLM_le _).trans (Lp.norm_top_le_of_ae_bound ((norm_nonneg _).trans hξ)
    (by filter_upwards [hg.coeFn_toLp, h] with ξ hξ hξ'; rwa [hξ]))

theorem fourierMultiplierCLM_sub :
    fourierMultiplierCLM F (m₁ - m₂) = fourierMultiplierCLM F m₁ - fourierMultiplierCLM F m₂ :=
  map_sub (AddMonoidHom.mk' (fourierMultiplierCLM F) fourierMultiplierCLM_add) m₁ m₂

/-- Two multipliers commute, since their symbols do. -/
theorem fourierMultiplierCLM_fourierMultiplierCLM_comm :
    fourierMultiplierCLM F m₁ (fourierMultiplierCLM F m₂ f) =
      fourierMultiplierCLM F m₂ (fourierMultiplierCLM F m₁ f) := by
  have h : (m₁ • m₂ : Lp ℂ ∞ (volume : Measure E)) = m₂ • m₁ := by
    apply Lp.ext
    filter_upwards [coeFn_lpSMul (r := ∞) m₁ m₂, coeFn_lpSMul (r := ∞) m₂ m₁] with ξ h₁ h₂
    rw [h₁, h₂, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, mul_comm]
  rw [fourierMultiplierCLM_fourierMultiplierCLM_apply,
    fourierMultiplierCLM_fourierMultiplierCLM_apply, h]

end MeasureTheory.Lp
