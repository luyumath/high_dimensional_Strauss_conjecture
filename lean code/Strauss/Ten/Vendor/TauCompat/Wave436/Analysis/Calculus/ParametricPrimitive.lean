-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified for 4.36 from TauCeti bc7cb2e1, ParametricPrimitive.lean.
-- Selected L112–end and adjusted imports to those used by these results.
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

public section

open MeasureTheory Set

namespace intervalIntegral

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H]
  [NormedSpace ℝ H]

/-- **Differentiation of a parametric primitive.** Let `f : H → ℝ → E` be jointly continuous and
differentiable in its first variable, with derivative `f' x t` jointly continuous in `(x, t)`. Then
the parametric primitive `(x, b) ↦ ∫ t in a₀..b, f x t` is strictly differentiable, with partial
derivative `∫ t in a₀..b, f' x t` in `x` and `f x b` in `b`. No differentiability in `t` is
needed. -/
theorem hasStrictFDerivAt_parametric_primitive [CompleteSpace E] {f : H → ℝ → E}
    {f' : H → ℝ → H →L[ℝ] E} (a₀ : ℝ) (hf : Continuous (Function.uncurry f))
    (hf' : ∀ x t, HasFDerivAt (f · t) (f' x t) x) (hf'c : Continuous (Function.uncurry f'))
    (p : H × ℝ) :
    HasStrictFDerivAt (fun p : H × ℝ ↦ ∫ t in a₀..p.2, f p.1 t)
      ((∫ t in a₀..p.2, f' p.1 t).coprod (ContinuousLinearMap.toSpanSingleton ℝ (f p.1 p.2)))
      p := by
  have hfx (x : H) : Continuous (f x) := hf.comp (Continuous.prodMk_right x)
  have hfd : ∀ x t, fderiv ℝ (f · t) x = f' x t := fun x t ↦ (hf' x t).fderiv
  have h₁ (q : H × ℝ) :
      HasFDerivAt (fun x ↦ ∫ t in a₀..q.2, f x t) (∫ t in a₀..q.2, f' q.1 t) q.1 := by
    have h := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (f := f) (x₀ := q.1)
      (u := Set.univ) Filter.univ_mem (a := a₀) (b := q.2) hf.continuousOn
      (fun t _ x _ ↦ (hf' x t).differentiableAt.differentiableWithinAt)
      (by simp only [hfd]; exact hf'c.continuousOn)
    simpa only [hfd] using h
  have h₂ (q : H × ℝ) : HasFDerivAt (fun b ↦ ∫ t in a₀..b, f q.1 t)
      (ContinuousLinearMap.toSpanSingleton ℝ (f q.1 q.2)) q.2 :=
    ((hfx q.1).integral_hasStrictDerivAt a₀ q.2).hasDerivAt.hasFDerivAt
  have hc₂ : Continuous fun q : H × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (f q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp hf
  exact hasStrictFDerivAt_uncurry_coprod (f := fun x b ↦ ∫ t in a₀..b, f x t)
    (f₁ := fun x b ↦ ∫ t in a₀..b, f' x t)
    (f₂ := fun x b ↦ ContinuousLinearMap.toSpanSingleton ℝ (f x b))
    (Filter.Eventually.of_forall h₁) (Filter.Eventually.of_forall h₂)
    (continuous_parametric_primitive_of_continuous hf'c).continuousAt hc₂.continuousAt

/-- **The Leibniz integral rule with a variable upper limit.** Let `f : H → ℝ → E` be jointly
continuous and differentiable in its first variable, with derivative `f' x t` jointly continuous in
`(x, t)`, and let the upper limit `c` have derivative `c'` at `x₀`. Then
`x ↦ ∫ t in a₀..c x, f x t` has derivative `(∫ t in a₀..c x₀, f' x₀ t) + c'.smulRight (f x₀ (c x₀))`
at `x₀`. -/
theorem hasFDerivAt_parametric_primitive_comp [CompleteSpace E] {f : H → ℝ → E}
    {f' : H → ℝ → H →L[ℝ] E} {c : H → ℝ} {c' : H →L[ℝ] ℝ} {x₀ : H} (a₀ : ℝ)
    (hf : Continuous (Function.uncurry f)) (hf' : ∀ x t, HasFDerivAt (f · t) (f' x t) x)
    (hf'c : Continuous (Function.uncurry f')) (hc : HasFDerivAt c c' x₀) :
    HasFDerivAt (fun x ↦ ∫ t in a₀..c x, f x t)
      ((∫ t in a₀..c x₀, f' x₀ t) + c'.smulRight (f x₀ (c x₀))) x₀ := by
  have h := (hasStrictFDerivAt_parametric_primitive a₀ hf hf' hf'c (x₀, c x₀)).hasFDerivAt.comp x₀
    ((hasFDerivAt_id x₀).prodMk hc)
  exact h.congr_fderiv (by ext v; simp)

/-- **The Leibniz integral rule with a variable upper limit**, for a real parameter. Let
`f : ℝ → ℝ → E` be jointly continuous and differentiable in its first variable, with derivative
`f' x t` jointly continuous in `(x, t)`, and let the upper limit `c` have derivative `c'` at `x₀`.
Then `d/dx ∫ t in a₀..c x, f x t = c' • f x₀ (c x₀) + ∫ t in a₀..c x₀, f' x₀ t` at `x₀`. -/
theorem hasDerivAt_parametric_primitive_comp [CompleteSpace E] {f f' : ℝ → ℝ → E} {c : ℝ → ℝ}
    {c' x₀ : ℝ} (a₀ : ℝ) (hf : Continuous (Function.uncurry f))
    (hf' : ∀ x t, HasDerivAt (f · t) (f' x t) x) (hf'c : Continuous (Function.uncurry f'))
    (hc : HasDerivAt c c' x₀) :
    HasDerivAt (fun x ↦ ∫ t in a₀..c x, f x t) (c' • f x₀ (c x₀) + ∫ t in a₀..c x₀, f' x₀ t)
      x₀ := by
  have hL : Continuous fun q : ℝ × ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' q.1 q.2) :=
    (ContinuousLinearMap.toSpanSingletonLIE ℝ E).continuous.comp hf'c
  have h := (hasFDerivAt_parametric_primitive_comp a₀ hf (fun x t ↦ (hf' x t).hasFDerivAt) hL
    hc.hasFDerivAt).hasDerivAt
  have hint : IntervalIntegrable (fun t ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x₀ t)) volume
      a₀ (c x₀) :=
    (hL.comp (Continuous.prodMk_right x₀)).intervalIntegrable _ _
  rw [add_apply, ContinuousLinearMap.intervalIntegral_apply hint] at h
  exact h.congr_deriv (by simp [add_comm])

end intervalIntegral

