-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T36 d91980bdc255e6e50506be147ad9bcb88eb9fcc0. See SourceParts.csv.
-- Modified from TauCeti d91980b, TauCeti/MeasureTheory/Integral/RieszThorin.lean (554381cc050ad32b8048106ca45ef070959ccb71).
-- Selected lines 80-213, 222-236, 265-266, 546-577. Adjusted imports, namespace, names and visibility.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Complex.Hadamard
public import Strauss.Ten.Vendor.TauCeti.Data.ENNReal.InterpolatedExponent
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.Duality
public import Strauss.Ten.Vendor.TauCompat.MeasureTheory.Function.Lp.IntermediateExponent
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Operator.Extension
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.SimpleFunc.Basic
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.SimpleFunc.Dense

@[expose] public section

open MeasureTheory Filter Complex
open scoped ENNReal NNReal

namespace TauCeti

variable {α β γ ι : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {μ : Measure α} {ν : Measure β} {ρ : Measure γ}

namespace StripSimple

/-- `powSign w c = (c / |c|) |c| ^ w`, with `powSign w 0 = 0`. -/
noncomputable def powSign (w c : ℂ) : ℂ := c / (‖c‖ : ℂ) * exp (w * (Real.log ‖c‖ : ℂ))

theorem powSign_one (c : ℂ) : powSign 1 c = c := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, one_mul, ← ofReal_exp, Real.exp_log hpos,
      div_mul_cancel₀ _ (ofReal_ne_zero.2 hpos.ne')]

theorem powSign_zero_right (w : ℂ) : powSign w 0 = 0 := by simp [powSign]

theorem norm_powSign_le (w c : ℂ) : ‖powSign w c‖ ≤ ‖c‖ ^ w.re := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right, Real.rpow_nonneg]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul, Real.rpow_def_of_pos hpos]
    simp [mul_comm]

theorem norm_powSign_le_exp (w c : ℂ) :
    ‖powSign w c‖ ≤ Real.exp (|w.re| * |Real.log ‖c‖|) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [powSign_zero_right]
  · have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [powSign, norm_mul, norm_div, norm_exp, norm_real, Real.norm_of_nonneg hpos.le,
      div_self hpos.ne', one_mul]
    gcongr
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
    exact (le_abs_self _).trans (abs_mul _ _).le

/-- The exponent of the analytic family, `1 + (z - θ) κ`. It equals `1` at `z = θ`; for the slope
`κ` of `TauCeti.exists_slope_of_inv_eq`, its real part moves the interpolated exponent to the
endpoint exponents on the lines `Re z = 0` and `Re z = 1`. -/
noncomputable def expo (θ κ : ℝ) (z : ℂ) : ℂ := 1 + (z - θ) * (κ : ℂ)

theorem re_expo (θ κ : ℝ) (z : ℂ) : (expo θ κ z).re = 1 + (z.re - θ) * κ := by
  simp [expo]

theorem expo_self (θ κ : ℝ) : expo θ κ θ = 1 := by simp [expo]

theorem abs_re_expo_le {θ κ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) :
    |(expo θ κ z).re| ≤ 1 + |κ| := by
  rw [re_expo]
  have h1 : |z.re - θ| ≤ 1 := abs_le.2 ⟨by linarith [hz.1, hθ.2], by linarith [hz.2, hθ.1]⟩
  calc _ ≤ |(1 : ℝ)| + |(z.re - θ) * κ| := abs_add_le _ _
    _ ≤ 1 + 1 * |κ| := by
        rw [abs_one, abs_mul]; gcongr
    _ = _ := by ring

/-- On the closed strip `0 ≤ Re z ≤ 1` the members of the analytic family are bounded uniformly
in `z`. -/
theorem norm_powSign_expo_le {θ κ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.re ∈ Set.Icc (0 : ℝ) 1) (c : ℂ) :
    ‖powSign (expo θ κ z) c‖ ≤ Real.exp ((1 + |κ|) * |Real.log ‖c‖|) :=
  (norm_powSign_le_exp _ _).trans (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (abs_re_expo_le hθ hz) (abs_nonneg _)))

/-- The indicator of the fibre `u ⁻¹' {c}` of a simple function. -/
noncomputable def fiberInd (u : SimpleFunc γ ℂ) (c : ℂ) : SimpleFunc γ ℂ :=
  (SimpleFunc.const γ (1 : ℂ)).restrict (u ⁻¹' {c})

theorem fiberInd_apply (u : SimpleFunc γ ℂ) (c : ℂ) (x : γ) :
    fiberInd u c x = if u x = c then 1 else 0 := by
  simp only [fiberInd, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), SimpleFunc.coe_const]
  by_cases h : u x = c <;> simp [h]

theorem smul_fiberInd (u : SimpleFunc γ ℂ) (a c : ℂ) :
    a • fiberInd u c = (SimpleFunc.const γ a).restrict (u ⁻¹' {c}) := by
  ext x
  simp [fiberInd_apply, SimpleFunc.restrict_apply _ (u.measurableSet_fiber c), Set.indicator]

theorem map_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) :
    u.map ψ = ∑ c ∈ u.range, ψ c • fiberInd u c := by
  simp_rw [smul_fiberInd]
  exact u.map_eq_sum_restrict_const ψ

theorem map_apply_eq_sum (u : SimpleFunc γ ℂ) (ψ : ℂ → ℂ) (x : γ) :
    u.map ψ x = ∑ c ∈ u.range, ψ c * fiberInd u c x := by
  rw [u.map_apply_eq_sum_restrict_const]
  simp_rw [← smul_fiberInd, _root_.smul_apply, smul_eq_mul]

theorem integral_map_powSign_eq_sum (T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ))
    (f : SimpleFunc α ℂ) (g : SimpleFunc β ℂ) (w w' : ℂ)
    (hint : ∀ c ∈ f.range, c ≠ 0 → ∀ d ∈ g.range, d ≠ 0 →
      Integrable (fun y => T (fiberInd f c) y * fiberInd g d y) ν) :
    ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν =
      ∑ c ∈ f.range, ∑ d ∈ g.range,
        powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
  have hT : ⇑(T (f.map (powSign w))) =ᵐ[ν]
      fun y => ∑ c ∈ f.range, powSign w c * T (fiberInd f c) y := by
    rw [map_eq_sum, map_sum]
    simp_rw [map_smul]
    filter_upwards [(AEEqFun.coeFn_finsetSum _ _).trans
      (eventuallyEq_sum fun c _ => AEEqFun.coeFn_smul (powSign w c) (T (fiberInd f c)))]
      with y hy
    rw [hy, Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul]
  -- Each term is integrable: it vanishes unless `c ≠ 0` and `d ≠ 0`.
  have hterm : ∀ c ∈ f.range, ∀ d ∈ g.range, Integrable (fun y =>
      powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y)) ν := by
    intro c hc d hd
    rcases eq_or_ne c 0 with rfl | hc0
    · simp [powSign_zero_right]
    rcases eq_or_ne d 0 with rfl | hd0
    · simp [powSign_zero_right]
    exact (hint c hc hc0 d hd hd0).const_mul _
  calc ∫ y, T (f.map (powSign w)) y * g.map (powSign w') y ∂ν
      = ∫ y, ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * (T (fiberInd f c) y * fiberInd g d y) ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hT] with y hy
        rw [hy, map_apply_eq_sum g, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    _ = ∑ c ∈ f.range, ∑ d ∈ g.range,
          powSign w c * powSign w' d * ∫ y, T (fiberInd f c) y * fiberInd g d y ∂ν := by
        rw [integral_finsetSum _ fun c hc => integrable_finsetSum _ fun d hd => hterm c hc d hd]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [integral_finsetSum _ fun d hd => hterm c hc d hd]
        exact Finset.sum_congr rfl fun d _ => integral_const_mul _ _

/-- A fibre indicator of a simple function is in `Lᵗ` as soon as some member `u_w` of the
analytic family through `u` is. -/
theorem memLp_fiberInd (u : SimpleFunc γ ℂ) {t : ℝ≥0∞} {w c : ℂ} (hc : c ≠ 0)
    (hu : MemLp (u.map (powSign w)) t ρ) : MemLp (fiberInd u c) t ρ := by
  have hne : powSign w c ≠ 0 := by
    have : (c / (‖c‖ : ℂ)) ≠ 0 := div_ne_zero hc (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hc))
    simpa [powSign] using this
  refine hu.of_le_mul (fiberInd u c).aestronglyMeasurable (c := ‖powSign w c‖⁻¹)
    (ae_of_all _ fun x => ?_)
  rw [fiberInd_apply, SimpleFunc.map_apply]
  split_ifs with h
  · rw [h, norm_one, inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  · simp only [norm_zero]
    positivity

theorem map_powSign_one (u : SimpleFunc γ ℂ) : u.map (powSign 1) = u :=
  SimpleFunc.ext fun x => powSign_one (u x)

end StripSimple
end TauCeti

namespace ContinuousLinearMap

open TauCeti

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
  {ν : Measure β}

/-- The restriction of `T` to the simple functions in `L²` extends to a linear map on all simple
functions, as the Riesz–Thorin theorem requires. -/
theorem exists_stripMap_eq_toLp (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) :
    ∃ U : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ),
      ∀ (s : SimpleFunc α ℂ) (hs : MemLp s 2 μ), U s = T (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc α ℂ) :=
    { carrier := {s | MemLp s 2 μ}
      add_mem' := fun ha hb ↦ ha.add hb
      zero_mem' := MemLp.zero
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ (T (s.2.toLp s) : β →ₘ[ν] ℂ)
      map_add' := fun a b ↦ by
        have h : T ((a + b).2.toLp (↑(a + b) : SimpleFunc α ℂ)) =
            T (a.2.toLp a) + T (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h
      map_smul' := fun c a ↦ by
        have h : T ((c • a).2.toLp (↑(c • a) : SimpleFunc α ℂ)) = c • T (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg T (MemLp.toLp_congr _ _ (by simp))
        exact congrArg (fun u : Lp ℂ 2 ν ↦ (u : β →ₘ[ν] ℂ)) h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

end ContinuousLinearMap
