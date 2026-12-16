-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e1eadb2c76f818a520eb6957b25df51b1f for Lean 4.36.0.
-- Dilation:274-306,391-397, LpSpace:231-269, L2Multiplier/Basic:886-913, PhaseGroup:630-689.
-- Imports adjusted. Specialize the normalized dilation scalar field to the 4.36 real API.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Dilation
public import Strauss.Ten.Vendor.TauCeti.Analysis.Fourier.LpSpace
public import Strauss.Ten.Vendor.TauCeti.Analysis.Fourier.ChangeOfVariables
public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.PhaseGroup

public section

open MeasureTheory Filter FourierTransform
open scoped ENNReal SchwartzMap

namespace MeasureTheory.Measure
open Module
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℝ}

/-- The normalized dilation of a class with representative `g` is almost everywhere
`r ^ (-n / p) • g (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_of_ae_eq (hr : 0 < r) {f : Lp F p μ} {g : E → F} (hf : f =ᵐ[μ] g) :
    ⇑(dilateLp μ p r hr f) =ᵐ[μ]
      fun x ↦ r ^ (-((finrank ℝ E : ℝ) / p.toReal)) • g (r⁻¹ • x) := by
  filter_upwards [coeFn_dilateLp hr f,
    (quasiMeasurePreserving_smul μ (inv_ne_zero hr.ne')).ae_eq_comp hf] with x hx hy
  simp only [Function.comp_apply] at hy
  rw [hx, hy]

/-- At `p = ∞` the normalized dilation carries no weight: it is almost everywhere the plain
precomposition `f (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_top (hr : 0 < r) (f : Lp F ∞ μ) :
    ⇑(dilateLp μ ∞ r hr f) =ᵐ[μ] fun x ↦ f (r⁻¹ • x) := by
  simpa using coeFn_dilateLp hr f

/-- At `p = ∞` the normalized dilation of a class with representative `g` is almost everywhere
`g (r⁻¹ • ·)`. -/
theorem coeFn_dilateLp_top_of_ae_eq (hr : 0 < r) {f : Lp F ∞ μ} {g : E → F} (hf : f =ᵐ[μ] g) :
    ⇑(dilateLp μ ∞ r hr f) =ᵐ[μ] fun x ↦ g (r⁻¹ • x) := by
  simpa using coeFn_dilateLp_of_ae_eq hr hf

variable (μ) in
/-- **`Lᵠ` seminorm of a dilate with an arbitrary normalization:**
`‖r ^ (-a) • u (r⁻¹ • ·)‖_q = r ^ (n / q - a) * ‖u‖_q` for `r > 0`. The exponent `n / q` is
`n / q.toReal`, which is `0` at `q = 0` and `q = ∞`. -/
theorem eLpNorm_rpow_neg_smul_comp_inv_smul (u : E → F) (hr : 0 < r) (a : ℝ) (q : ℝ≥0∞) :
    eLpNorm (fun x ↦ r ^ (-a) • u (r⁻¹ • x)) q μ =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - a)) * eLpNorm u q μ := by
  have h : (fun x ↦ r ^ (-a) • u (r⁻¹ • x)) = r ^ (-a) • fun x ↦ u (r⁻¹ • x) := rfl
  rw [h, eLpNorm_const_smul, eLpNorm_comp_inv_smul μ u hr.ne', ← mul_assoc, abs_of_pos hr,
    Real.eNorm_eq_ofReal (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr,
    neg_add_eq_sub]

/-- **`Lᵠ` seminorm of a normalized dilate:** the normalized dilation of `Lᵖ` by `r > 0`
multiplies every `Lᵠ` seminorm by `r ^ (n / q - n / p)`, so it preserves the `Lᵖ` norm. -/
theorem eLpNorm_dilateLp (hr : 0 < r) (f : Lp F p μ) (q : ℝ≥0∞) :
    eLpNorm (dilateLp μ p r hr f) q μ =
      ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / q.toReal - finrank ℝ E / p.toReal)) *
        eLpNorm f q μ := by
  rw [eLpNorm_congr_ae (coeFn_dilateLp hr f), eLpNorm_rpow_neg_smul_comp_inv_smul μ _ hr]

end MeasureTheory.Measure

namespace MeasureTheory.Lp
open Measure Module
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- `MeasureTheory.Lp.fourier_dilateLp` for the class of a Schwartz function. -/
private theorem fourier_dilateLp_toLp {r : ℝ} (hr : 0 < r) (φ : 𝓢(E, F)) :
    𝓕 (dilateLp volume 2 r hr (φ.toLp 2)) =
      dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 (φ.toLp 2)) := by
  set g : E → F := fun x ↦ r ^ (-((finrank ℝ E : ℝ) / 2)) • φ (r⁻¹ • x)
  -- The dilated class is represented by the dilated Schwartz function `g`.
  have hg : ⇑(dilateLp volume 2 r hr (φ.toLp 2)) =ᵐ[volume] g := by
    simpa only [ENNReal.toReal_ofNat] using
      coeFn_dilateLp_of_ae_eq hr (φ.coeFn_toLp 2)
  have hg₂ : MemLp g 2 volume := (Lp.memLp _).ae_eq hg
  have hg₁ : Integrable g volume := (φ.integrable.comp_smul (inv_ne_zero hr.ne')).smul _
  have hD : dilateLp volume 2 r hr (φ.toLp 2) = hg₂.toLp g :=
    Lp.ext (hg.trans hg₂.coeFn_toLp.symm)
  rw [hD]
  refine Lp.ext ?_
  rw [SchwartzMap.toLp_fourier_eq]
  filter_upwards [hg₁.coeFn_fourier_toLp hg₂,
    coeFn_dilateLp_of_ae_eq (inv_pos.2 hr) ((𝓕 φ).coeFn_toLp 2)] with ξ h₁ h₂
  rw [h₁, h₂, ENNReal.toReal_ofNat]
  have hc : 𝓕 g ξ = r ^ (-((finrank ℝ E : ℝ) / 2)) • 𝓕 (fun x ↦ φ (r⁻¹ • x)) ξ := by
    simp only [g, Real.fourier_eq, smul_comm _ (r ^ (-((finrank ℝ E : ℝ) / 2))), integral_smul]
  rw [hc, TauCeti.fourier_comp_smul, inv_inv, smul_smul]
  congr 1
  rw [abs_of_pos (by positivity), inv_pow, inv_inv, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le,
    ← Real.rpow_add_natCast hr.ne']
  ring_nf

/-- **The `L²` Fourier transform of a dilation.** The Fourier transform on `L²` turns the normalized
dilation by `r > 0` into the normalized dilation by `r⁻¹`: replacing `f` by
`r ^ (-n/2) • f (r⁻¹ • ·)` replaces `𝓕 f` by `r ^ (n/2) • 𝓕 f (r • ·)`. -/
theorem fourier_dilateLp {r : ℝ} (hr : 0 < r) (f : Lp F 2 (volume : Measure E)) :
    𝓕 (dilateLp volume 2 r hr f) = dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) := by
  have hc₁ : Continuous fun f : Lp F 2 (volume : Measure E) ↦ 𝓕 (dilateLp volume 2 r hr f) :=
    FourierTransform.continuous_fourier.comp (dilateLp volume 2 r hr).continuous
  have hc₂ : Continuous fun f : Lp F 2 (volume : Measure E) ↦
      dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) :=
    (dilateLp volume 2 r⁻¹ (inv_pos.2 hr)).continuous.comp FourierTransform.continuous_fourier
  exact congrFun ((SchwartzMap.denseRange_toLpCLM (F := F) (E := E) (p := 2) (μ := volume)
    ENNReal.ofNat_ne_top).equalizer hc₁ hc₂ (funext fun φ ↦ fourier_dilateLp_toLp hr φ)) f

/-- The Fourier-side identity behind `MeasureTheory.Lp.fourierMultiplierCLM_dilateLp`. -/
private theorem coeFn_fourier_dilateLp_aux {r : ℝ} (hr : 0 < r) (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    ⇑(m • dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 f) : Lp F 2 (volume : Measure E)) =ᵐ[volume]
      dilateLp volume 2 r⁻¹ (inv_pos.2 hr)
        (dilateLp volume ∞ r hr m • 𝓕 f : Lp F 2 (volume : Measure E)) := by
  filter_upwards [coeFn_lpSMul (r := 2) m (dilateLp volume 2 r⁻¹ (inv_pos.2 hr) (𝓕 f)),
    coeFn_dilateLp (μ := volume) (p := 2) (inv_pos.2 hr) (𝓕 f),
    coeFn_dilateLp_of_ae_eq (inv_pos.2 hr)
      (coeFn_lpSMul (r := 2) (dilateLp volume ∞ r hr m) (𝓕 f)),
    (quasiMeasurePreserving_smul (volume : Measure E) (inv_ne_zero (inv_pos.2 hr).ne')).ae_eq_comp
      (coeFn_dilateLp_top (μ := volume) hr m)] with ξ h₁ h₂ h₃ h₄
  simp only [Function.comp_apply] at h₄
  rw [h₁, Pi.smul_apply', h₂, h₃, Pi.smul_apply', h₄, inv_inv, inv_smul_smul₀ hr.ne', smul_comm]

/-- **Conjugating a Fourier multiplier by a dilation dilates its symbol.** For `r > 0`, the
multiplier with symbol `m` applied after the normalized dilation `D_r` of `L²` is `D_r` applied
after the multiplier with the dilated symbol `m (r⁻¹ • ·)`, the dilation by `r` on `L^∞`. -/
theorem fourierMultiplierCLM_dilateLp {r : ℝ} (hr : 0 < r) (m : Lp ℂ ∞ (volume : Measure E))
    (f : Lp F 2 (volume : Measure E)) :
    fourierMultiplierCLM F m (dilateLp volume 2 r hr f) =
      dilateLp volume 2 r hr (fourierMultiplierCLM F (dilateLp volume ∞ r hr m) f) := by
  have key : 𝓕 (fourierMultiplierCLM F m (dilateLp volume 2 r hr f)) =
      𝓕 (dilateLp volume 2 r hr (fourierMultiplierCLM F (dilateLp volume ∞ r hr m) f)) := by
    rw [fourier_fourierMultiplierCLM, fourier_dilateLp, fourier_dilateLp,
      fourier_fourierMultiplierCLM]
    exact Lp.ext (coeFn_fourier_dilateLp_aux hr m f)
  exact (fourierTransformₗᵢ E F).injective key

end MeasureTheory.Lp

namespace TauCeti
open Measure Module Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (ω : C(E, ℝ))
variable {ω} {k : ℕ}

/-- If the phase `ω` is positively homogeneous of degree `k`, dilating its phase symbol at time `t`
by `r > 0` gives the phase symbol at time `t / r ^ k`. -/
theorem dilateLp_toLp_phaseSymbol (hω : ∀ c : ℝ, 0 < c → ∀ ξ, ω (c • ξ) = c ^ k * ω ξ) {r : ℝ}
    (hr : 0 < r) (t : ℝ) :
    dilateLp volume ∞ r hr ((memLp_phaseSymbol ω t).toLp _) =
      (memLp_phaseSymbol ω (t / r ^ k)).toLp _ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilateLp_top_of_ae_eq hr (memLp_phaseSymbol ω t).coeFn_toLp,
    (memLp_phaseSymbol ω (t / r ^ k)).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, h₂, phaseSymbol_apply, phaseSymbol_apply, hω _ (inv_pos.2 hr), inv_pow, ← mul_assoc,
    ← div_eq_mul_inv]

/-- **Scaling of a homogeneous phase propagator.** If the phase `ω` is positively homogeneous of
degree `k`, then for the normalized dilation `D_r f = r ^ (-n/2) • f (r⁻¹ • ·)` of `L²`, `r > 0`,

`exp(itω(D)) (D_r f) = D_r (exp(i(t / r ^ k)ω(D)) f)`.

This is the scaling symmetry `u(x, t) ↦ u(x / r, t / r ^ k)` of the equation `∂ₜu = iω(D)u`: of
degree `2` for the Schrödinger equation and of degree `1` for the half-wave equation. -/
theorem phasePropagator_dilateLp (hω : ∀ c : ℝ, 0 < c → ∀ ξ, ω (c • ξ) = c ^ k * ω ξ) {r : ℝ}
    (hr : 0 < r) (t : ℝ) (f : Lp F 2 (volume : Measure E)) :
    phasePropagator F ω t (dilateLp volume 2 r hr f) =
      dilateLp volume 2 r hr (phasePropagator F ω (t / r ^ k) f) := by
  rw [phasePropagator_def, Lp.fourierMultiplierCLM_dilateLp, dilateLp_toLp_phaseSymbol hω,
    ← phasePropagator_def]

/-- **Scaling of the `Lʳ` norms of a homogeneous phase propagator.** If the phase `ω` is
positively homogeneous of degree `k`, the `Lʳ` norm of `exp(itω(D)) (D_l f)` is `l ^ (n/r - n/2)`
times the `Lʳ` norm of `exp(i(t / l ^ k)ω(D)) f`, where `n / r` is `n / r.toReal`, which is `0`
for `r = ∞`. -/
theorem eLpNorm_phasePropagator_dilateLp (hω : ∀ c : ℝ, 0 < c → ∀ ξ, ω (c • ξ) = c ^ k * ω ξ)
    {l : ℝ} (hl : 0 < l) (t : ℝ) (f : Lp F 2 (volume : Measure E)) (r : ℝ≥0∞) :
    eLpNorm (phasePropagator F ω t (dilateLp volume 2 l hl f)) r volume =
      ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2)) *
        eLpNorm (phasePropagator F ω (t / l ^ k) f) r volume := by
  rw [phasePropagator_dilateLp hω, eLpNorm_dilateLp, ENNReal.toReal_ofNat]

/-- **Scaling of the mixed norms of a homogeneous phase propagator.** If the phase `ω` is
positively homogeneous of degree `k`, then for `q ≠ 0`, dilating the datum by `l` multiplies the
mixed norm `‖exp(itω(D)) f‖_{L^q_t L^r_x}`, `t ∈ ℝ`, by `l ^ (n/r - n/2 + k/q)`, where `n / r`
and `k / q` are `n / r.toReal` and `k / q.toReal`, which are `0` for an infinite exponent. -/
theorem eLpNorm_eLpNorm_phasePropagator_dilateLp
    (hω : ∀ c : ℝ, 0 < c → ∀ ξ, ω (c • ξ) = c ^ k * ω ξ) {l : ℝ} (hl : 0 < l)
    (f : Lp F 2 (volume : Measure E)) {q : ℝ≥0∞} (hq : q ≠ 0) (r : ℝ≥0∞) :
    eLpNorm (fun t ↦ eLpNorm (phasePropagator F ω t (dilateLp volume 2 l hl f)) r volume) q
        volume =
      ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2 + k / q.toReal)) *
        eLpNorm (fun t ↦ eLpNorm (phasePropagator F ω t f) r volume) q volume := by
  have h : (fun t ↦ eLpNorm (phasePropagator F ω t (dilateLp volume 2 l hl f)) r volume) =
      fun t ↦ ENNReal.ofReal (l ^ ((finrank ℝ E : ℝ) / r.toReal - finrank ℝ E / 2)) *
        eLpNorm (phasePropagator F ω ((l ^ k)⁻¹ • t) f) r volume := by
    funext t
    rw [eLpNorm_phasePropagator_dilateLp hω hl, smul_eq_mul, inv_mul_eq_div]
  rw [h, eLpNorm_const_mul_ennreal_of_pos (pos_iff_ne_zero.2 hq),
    eLpNorm_comp_inv_smul (volume : Measure ℝ)
      (fun s ↦ eLpNorm (phasePropagator F ω s f) r volume) (pow_ne_zero k hl.ne'),
    finrank_self, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), abs_of_pos (pow_pos hl k),
    ← Real.rpow_natCast_mul hl.le, ← Real.rpow_add hl]
  congr 3
  ring

end TauCeti
