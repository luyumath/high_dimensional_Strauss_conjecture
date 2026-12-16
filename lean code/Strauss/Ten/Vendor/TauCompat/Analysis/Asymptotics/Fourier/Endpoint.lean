-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Modified from TauCeti bc7cb2e, Analysis/Asymptotics/Fourier/Endpoint.lean.
-- Selected compact-interval integration by parts only, with Mathlib imports for Lean 4.36.0.
-- Original Git blob cbe105894773e396b009593dfb2a267a2eabf136.
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public section

noncomputable section

open Complex Filter Finset MeasureTheory Set intervalIntegral
open scoped ContDiff Real Topology

namespace Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem hasDerivAt_cexp_mul_I (x t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I))
      (((x : ℂ) * I) * cexp (((x * t : ℝ) : ℂ) * I)) t := by
  have h : HasDerivAt (fun t : ℝ => ((x * t : ℝ) : ℂ) * I) ((x : ℂ) * I) t := by
    simpa using ((hasDerivAt_id t).const_mul x).ofReal_comp.mul_const I
  simpa [mul_comm] using h.cexp

private theorem continuous_cexp_mul_I (x : ℝ) :
    Continuous fun t : ℝ => cexp (((x * t : ℝ) : ℂ) * I) := by
  fun_prop
section Compact

variable [CompleteSpace E]

/-- One integration by parts in a Fourier integral. -/
theorem integral_cexp_smul_eq_of_hasDerivAt {u u' : ℝ → E} {a b x : ℝ} (hab : a ≤ b) (hx : x ≠ 0)
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hint : IntervalIntegrable u' volume a b) :
    ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • u t =
      (I / x) • (cexp (((x * a : ℝ) : ℂ) * I) • u a - cexp (((x * b : ℝ) : ℂ) * I) • u b) +
        (I / x) • ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • u' t := by
  have hec := continuous_cexp_mul_I x
  have hibp := integral_smul_deriv_eq_deriv_smul_of_hasDerivAt
    (u := fun t => cexp (((x * t : ℝ) : ℂ) * I)) (v := u) hec.continuousOn (uIcc_of_le hab ▸ hu)
    (fun t _ => hasDerivAt_cexp_mul_I x t)
    (fun t ht => hu' t (by rwa [min_eq_left hab, max_eq_right hab] at ht))
    ((hec.const_smul ((x : ℂ) * I)).intervalIntegrable a b) hint
  have hsm : ∫ t in a..b, ((x : ℂ) * I * cexp (((x * t : ℝ) : ℂ) * I)) • u t =
      ((x : ℂ) * I) • ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • u t := by
    rw [← intervalIntegral.integral_smul]
    simp only [smul_smul]
  rw [hsm] at hibp
  have hk : (I / (x : ℂ)) * ((x : ℂ) * I) = -1 := by
    field_simp [ofReal_ne_zero.2 hx]
    simp
  calc ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • u t
      = -((I / (x : ℂ)) • (((x : ℂ) * I) • ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • u t)) := by
        rw [smul_smul, hk, neg_smul, one_smul, neg_neg]
    _ = _ := by
        rw [hibp]
        simp only [smul_sub]
        abel

/-- The exact formula after `n` integrations by parts, for a family `g` of successive
derivatives. -/
theorem integral_cexp_smul_eq_sum_add_of_hasDerivAt {g : ℕ → ℝ → E} {a b x : ℝ} (hab : a ≤ b)
    (hx : x ≠ 0) {n : ℕ} (hcont : ∀ i < n, ContinuousOn (g i) (Icc a b))
    (hderiv : ∀ i < n, ∀ t ∈ Ioo a b, HasDerivAt (g i) (g (i + 1) t) t)
    (hint : IntervalIntegrable (g n) volume a b) :
    ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • g 0 t =
      ∑ s ∈ range n, (I / x) ^ (s + 1) •
          (cexp (((x * a : ℝ) : ℂ) * I) • g s a - cexp (((x * b : ℝ) : ℂ) * I) • g s b) +
        (I / x) ^ n • ∫ t in a..b, cexp (((x * t : ℝ) : ℂ) * I) • g n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : IntervalIntegrable (g n) volume a b :=
      (hcont n (by omega)).intervalIntegrable_of_Icc hab
    rw [ih (fun i hi => hcont i (by omega)) (fun i hi => hderiv i (by omega)) hn,
      integral_cexp_smul_eq_of_hasDerivAt hab hx (hcont n (by omega)) (hderiv n (by omega)) hint,
      Finset.sum_range_succ, smul_add, smul_smul, smul_smul, add_assoc, ← pow_succ]

end Compact
end Asymptotics
