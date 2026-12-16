-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Fourier.ApproxIdentity
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Differences.Differences

/-!
# Differences of convolutions and dilations

Differences commute with convolution and dilation: `Δ_h^r (κ ⋆ f) = (Δ_h^r κ) ⋆ f` almost
everywhere for an integrable `κ` and `f ∈ L_p` (`Rd.higherDiff_conv_ae`), pointwise where
the convolutions with the translates of `κ` converge absolutely (`Rd.higherDiff_conv_apply`), and
`Δ_h^r (Φ_c) = (Δ_{ch}^r Φ)_c` (`Rd.higherDiff_dilate`).  Young's inequality then bounds the modulus
of a convolution by the `L_1` norms of the differences of the kernel (`Rd.lpModulus_convLp_le`).

Since translation is continuous in `L_p`, `1 ≤ p < ∞`, the modulus of smoothness of every
`f ∈ L_p` tends to zero with the scale: `ω_r(f, t)_p → 0` as `t → 0` for `r ≥ 1`
(`Rd.tendsto_smoothnessModulus`, `Rd.tendsto_lpModulus`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace Rd

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
/-- **Translates of convolutions**: `(κ ⋆ f)(x + c) = (κ(· + c) ⋆ f)(x)`, by the substitution
`y ↦ y + c`. -/
theorem conv_comp_add (K f : V → ℂ) (c x : V) :
    conv K f μ (x + c) = conv (fun y => K (y + c)) f μ x := by
  rw [conv_apply, conv_apply, ← integral_add_right_eq_self (fun y => K y * f (x + c - y)) c]
  congr 1
  funext y
  rw [show x + c - (y + c) = x - y by abel]

/-- **Differences of convolutions**: `Δ_h^r (κ ⋆ f) = (Δ_h^r κ) ⋆ f` almost everywhere, for an
integrable `κ` and `f ∈ L_p`, `1 ≤ p < ∞`. -/
theorem higherDiff_conv_ae {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) {K f : V → ℂ}
    (hK : Integrable K μ) (hf : MemLp f p μ) (r : ℕ) (h : V) :
    (fwdDiff h)^[r] (conv K f μ) =ᵐ[μ] conv ((fwdDiff h)^[r] K) f μ := by
  induction r with
  | zero => exact Filter.EventuallyEq.rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff_eq_sub,
      fwdDiff_eq_sub]
    have hKr : Integrable ((fwdDiff h)^[r] K) μ := integrable_higherDiff hK r h
    have h1 : (fun x => (fwdDiff h)^[r] (conv K f μ) (x + h)) =ᵐ[μ]
        conv (fun y => (fwdDiff h)^[r] K (y + h)) f μ := by
      refine (ae_comp_add_right ih h).trans (Filter.EventuallyEq.of_eq ?_)
      funext x
      exact conv_comp_add _ _ h x
    exact (h1.sub ih).trans (sub_conv_ae hp1 hp (hKr.comp_add_right h) hKr hf).symm

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **Differences of dilations**: `Δ_h^r (Φ_c) = (Δ_{ch}^r Φ)_c`. -/
theorem higherDiff_dilate (r : ℕ) (c : ℝ) (h : V) (Φ : V → ℂ) :
    (fwdDiff h)^[r] (dilate c Φ) = dilate c ((fwdDiff (c • h))^[r] Φ) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    simp only [fwdDiff, dilate, smul_add]
    ring

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The modulus of a convolution**: if `‖Δ_v^r κ‖_1 ≤ B` for `‖v‖ ≤ 2^(-k)`, then
`ω_r(κ ⋆ h, 2^(-k))_p ≤ B ‖h‖_p`, since `Δ_v^r (κ ⋆ h) = (Δ_v^r κ) ⋆ h` (Young's inequality). -/
theorem lpModulus_convLp_le (hp : p ≠ ∞) {K : V → ℂ} (hK : Integrable K μ) (r k : ℕ)
    {B : ℝ≥0∞} (hB : ∀ v : V, ‖v‖ ≤ 1 / 2 ^ k → eLpNorm ((fwdDiff v)^[r] K) 1 μ ≤ B)
    (h : Lp ℂ p μ) : lpModulus p r (convLp hp hK h) k ≤ B * ‖h‖ₑ := by
  rw [lpModulus, smoothnessModulus_congr_ae (convLp_apply_ae hp hK h)]
  refine iSup₂_le fun v hv => ?_
  rw [eLpNorm_congr_ae (higherDiff_conv_ae Fact.out hp hK (Lp.memLp h) r v), Lp.eNorm_def]
  exact (eLpNorm_conv_le Fact.out hp (integrable_higherDiff hK r v).aestronglyMeasurable
    (Lp.aestronglyMeasurable h)).trans (by gcongr; exact hB v hv)

/-! ### Moduli of smoothness at small scales -/

/-- **The modulus of smoothness tends to zero**: for `1 ≤ p < ∞`, every additive Haar measure
`μ`, every order `r ≥ 1` and every `f ∈ L_p(μ)`, `ω_r(f, t)_p → 0` as `t → 0`. For `‖h‖ ≤ t`,
`‖Δ_h^r f‖_p ≤ 2^(r-1) ‖Δ_h f‖_p` (`Rd.eLpNorm_higherDiff_le_two_pow_mul` for `Δ_h f`), and
`‖Δ_h f‖_p = ‖f(· + h) - f‖_p` is small for small `h`, since translation is continuous in `L_p`
(`Rd.continuous_eLpNorm_comp_sub_sub`). -/
theorem tendsto_smoothnessModulus (hp : p ≠ ∞) {r : ℕ} (hr : 1 ≤ r) {f : V → ℂ} (hf : MemLp f p μ) :
    Tendsto (smoothnessModulus μ r p f) (𝓝 0) (𝓝 0) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hc := (continuous_eLpNorm_comp_sub_sub (μ := μ) hp hf).tendsto 0
  simp only [sub_zero, sub_self, eLpNorm_fun_zero] at hc
  rw [ENNReal.tendsto_nhds_zero] at hc ⊢
  intro ε hε
  have h2 : (2 : ℝ≥0∞) ^ r ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2' : (2 : ℝ≥0∞) ^ r ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hc (ε / 2 ^ r) (ENNReal.div_pos hε.ne' h2'))
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun t ht => iSup₂_le fun h hh => ?_⟩
  have hht : dist (-h) 0 < δ := by
    rw [dist_zero_right, norm_neg]
    rw [Real.dist_eq, sub_zero] at ht
    exact hh.trans_lt ((le_abs_self t).trans_lt ht)
  have h1 := hball hht
  rw [show (fun x => f (x - -h) - f x) = fwdDiff h f by
    funext x; rw [fwdDiff, sub_neg_eq_add]] at h1
  rw [Function.iterate_succ_apply]
  calc eLpNorm ((fwdDiff h)^[r] (fwdDiff h f)) p μ
      ≤ 2 ^ r * eLpNorm (fwdDiff h f) p μ :=
        eLpNorm_higherDiff_le_two_pow_mul
          (aestronglyMeasurable_higherDiff hf.aestronglyMeasurable 1 h) Fact.out r h
    _ ≤ 2 ^ r * (ε / 2 ^ r) := by gcongr
    _ = ε := ENNReal.mul_div_cancel h2 h2'

/-- **The dyadic moduli tend to zero**: for `1 ≤ p < ∞`, every order `r ≥ 1` and every
`f ∈ L_p(μ)`, `ω_r(f, 2^(-k))_p → 0` as `k → ∞` (`Rd.tendsto_smoothnessModulus`, since
`2^(-k) → 0`). -/
theorem tendsto_lpModulus (hp : p ≠ ∞) {r : ℕ} (hr : 1 ≤ r) (f : Lp ℂ p μ) :
    Tendsto (lpModulus p r f) atTop (𝓝 0) := by
  have h2 : Tendsto (fun k : ℕ => (1 : ℝ) / 2 ^ k) atTop (𝓝 0) := by
    simpa only [one_div, inv_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
  exact (tendsto_smoothnessModulus hp hr (Lp.memLp f)).comp h2

end Rd

namespace Rd

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Differences of convolutions, pointwise -/

/-- **Differences of convolutions**: `Δ_h^r (κ ⋆ g) = (Δ_h^r κ) ⋆ g` where the convolutions with
the translates of `κ` converge absolutely. -/
theorem higherDiff_conv_apply {K g : V → ℂ}
    (hK : ∀ v x, Integrable (fun y => K (y + v) * g (x - y)) volume) (r : ℕ) (h x : V) :
    (fwdDiff h)^[r] (conv K g volume) x = conv ((fwdDiff h)^[r] K) g volume x := by
  rw [higherDiff_apply, conv_apply]
  simp_rw [higherDiff_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun l _ => ?_]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [conv_add_apply, ← integral_const_mul]
    congr 1
    funext y
    ring
  · exact ((hK ((l : ℝ) • h) x).const_mul ((-1 : ℂ) ^ (r - l) * (r.choose l : ℂ))).congr
      (Eventually.of_forall fun y => by ring)

end Rd
