-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified from TauCeti bc7cb2e1 for Lean 4.36.0.
-- PDE/Wave/Energy.lean L71–126 and StrongSolution.lean L125–end.
-- Use the compatibility imports for the propagators and their derivatives.
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.StrongIntegrals
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.PDE.Wave.Duhamel.Basic
import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import Mathlib.Tactic.Abel

public section

noncomputable section

open scoped FourierTransform Laplacian SchwartzMap Topology ENNReal ComplexInnerProductSpace
open MeasureTheory Filter Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- `u` is a **strong solution** of the wave equation `∂ₜ²u - Δu = G` on the set of times `s`, with
velocity `u'` and acceleration `u''`: within `s`, `u` has derivative `u'` and `u'` has derivative
`u''` in `L²`, and at every time of `s` the distributional Laplacian of `u` is the `L²` function
`u'' - G`. -/
structure IsWaveSolutionOn (u u' u'' G : ℝ → Lp F 2 (volume : Measure E)) (s : Set ℝ) : Prop where
  hasDerivWithinAt : ∀ t ∈ s, HasDerivWithinAt u (u' t) s t
  hasDerivWithinAt_deriv : ∀ t ∈ s, HasDerivWithinAt u' (u'' t) s t
  laplacian_eq : ∀ t ∈ s, Δ (u t : 𝓢'(E, F)) = ((u'' t - G t : Lp F 2 (volume : Measure E)) :
    𝓢'(E, F))

variable {u u' u'' G : ℝ → Lp F 2 (volume : Measure E)} {s : Set ℝ}

/-- A strong solution on `s` is one on every subset of `s`. -/
theorem IsWaveSolutionOn.mono (hu : IsWaveSolutionOn u u' u'' G s) {s' : Set ℝ} (hs : s' ⊆ s) :
    IsWaveSolutionOn u u' u'' G s' where
  hasDerivWithinAt t ht := (hu.hasDerivWithinAt t (hs ht)).mono hs
  hasDerivWithinAt_deriv t ht := (hu.hasDerivWithinAt_deriv t (hs ht)).mono hs
  laplacian_eq t ht := hu.laplacian_eq t (hs ht)

/-- For a strong solution of the free equation, the Laplacian is the acceleration. -/
theorem IsWaveSolutionOn.laplacian_eq_of_zero (hu : IsWaveSolutionOn u u' u'' 0 s) {t : ℝ}
    (ht : t ∈ s) : Δ (u t : 𝓢'(E, F)) = (u'' t : 𝓢'(E, F)) := by
  simpa only [Pi.zero_apply, sub_zero] using hu.laplacian_eq t ht

/-- **Existence of strong solutions.** If the Laplacians of `f` and `g` are the `L²` functions
`h₁` and `h₂`, then `u(t) = cos(tD) f + D⁻¹ sin(tD) g` is a strong solution of the free wave
equation on every set of times, with velocity `D⁻¹ sin(tD) h₁ + cos(tD) g` and acceleration
`cos(tD) h₁ + D⁻¹ sin(tD) h₂`. It has `u(0) = f` and `u'(0) = g`. -/
theorem isWaveSolutionOn_waveCosPropagator_add_waveSinPropagator
    {f g h₁ h₂ : Lp F 2 (volume : Measure E)} (hf : Δ (f : 𝓢'(E, F)) = (h₁ : 𝓢'(E, F)))
    (hg : Δ (g : 𝓢'(E, F)) = (h₂ : 𝓢'(E, F))) (s : Set ℝ) :
    IsWaveSolutionOn (fun t ↦ waveCosPropagator F t f + waveSinPropagator F t g)
      (fun t ↦ waveSinPropagator F t h₁ + waveCosPropagator F t g)
      (fun t ↦ waveCosPropagator F t h₁ + waveSinPropagator F t h₂) 0 s where
  hasDerivWithinAt t _ :=
    ((hasDerivAt_waveCosPropagator_apply hf t).add
      (hasDerivAt_waveSinPropagator_apply g t)).hasDerivWithinAt
  hasDerivWithinAt_deriv t _ :=
    ((hasDerivAt_waveSinPropagator_apply h₁ t).add
      (hasDerivAt_waveCosPropagator_apply hg t)).hasDerivWithinAt
  laplacian_eq t _ := by
    simp only [Pi.zero_apply, sub_zero, Lp.toTemperedDistribution_add,
      ← TemperedDistribution.laplacianCLM_apply, map_add]
    simp only [TemperedDistribution.laplacianCLM_apply, laplacian_waveCosPropagator_apply hf,
      laplacian_waveSinPropagator_apply hg]

variable {G H : ℝ → Lp F 2 (volume : Measure E)}

/-- **Duhamel's formula is a strong solution.** Let `Δf = h₁` and `Δg = h₂` with `h₁, h₂ ∈ L²`,
and let `G : ℝ → L²` be continuous with `Δ G(s) = H(s)` at every time for a continuous
`H : ℝ → L²`. Then `u = TauCeti.waveDuhamelSolution F f g G` is a strong solution of
`∂ₜ²u - Δu = G` on every set of times, with velocity
`D⁻¹ sin (tD) h₁ + cos (tD) g + ∫₀ᵗ cos ((t - s)D) G(s) ds` and acceleration
`cos (tD) h₁ + D⁻¹ sin (tD) h₂ + G(t) + ∫₀ᵗ D⁻¹ sin ((t - s)D) H(s) ds`. At `t = 0` the velocity
is `g`, and `u(0) = f` (`TauCeti.waveDuhamelSolution_zero`). -/
theorem isWaveSolutionOn_waveDuhamelSolution {f g h₁ h₂ : Lp F 2 (volume : Measure E)}
    (hf : Δ (f : 𝓢'(E, F)) = (h₁ : 𝓢'(E, F))) (hg : Δ (g : 𝓢'(E, F)) = (h₂ : 𝓢'(E, F)))
    (hG : Continuous G) (hH : Continuous H)
    (hGH : ∀ s, Δ (G s : 𝓢'(E, F)) = (H s : 𝓢'(E, F))) (s : Set ℝ) :
    IsWaveSolutionOn (waveDuhamelSolution F f g G)
      (fun t ↦ waveSinPropagator F t h₁ + waveCosPropagator F t g +
        ∫ τ in (0 : ℝ)..t, waveCosPropagator F (t - τ) (G τ))
      (fun t ↦ waveCosPropagator F t h₁ + waveSinPropagator F t h₂ + G t +
        ∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ)) G s where
  hasDerivWithinAt t _ := by
    rw [funext (waveDuhamelSolution_def f g G)]
    exact ((hasDerivAt_waveCosPropagator_apply hf t).add (hasDerivAt_waveSinPropagator_apply g t)
      |>.add (hasDerivAt_integral_waveSinPropagator_sub hG t)).hasDerivWithinAt
  hasDerivWithinAt_deriv t _ := by
    have h := ((hasDerivAt_waveSinPropagator_apply h₁ t).add
      (hasDerivAt_waveCosPropagator_apply hg t)).add
        (hasDerivAt_integral_waveCosPropagator_sub hG hH hGH t)
    rw [← add_assoc] at h
    exact h.hasDerivWithinAt
  laplacian_eq t _ := by
    have hsub : waveCosPropagator F t h₁ + waveSinPropagator F t h₂ + G t +
        (∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ)) - G t =
        waveCosPropagator F t h₁ + waveSinPropagator F t h₂ +
          ∫ τ in (0 : ℝ)..t, waveSinPropagator F (t - τ) (H τ) := by
      abel
    rw [hsub, waveDuhamelSolution_def]
    simp only [Lp.toTemperedDistribution_add, ← TemperedDistribution.laplacianCLM_apply, map_add]
    simp only [TemperedDistribution.laplacianCLM_apply, laplacian_waveCosPropagator_apply hf,
      laplacian_waveSinPropagator_apply hg,
      laplacian_integral_waveSinPropagator_sub (hG.intervalIntegrable 0 t)
        (hH.intervalIntegrable 0 t) (ae_of_all _ fun τ _ ↦ hGH τ)]

end TauCeti

