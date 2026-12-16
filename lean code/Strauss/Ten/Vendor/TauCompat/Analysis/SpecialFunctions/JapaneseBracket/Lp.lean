-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T36 d91980bdc255e6e50506be147ad9bcb88eb9fcc0. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Strauss.Ten.Vendor.TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre

/- From TauCeti d91980bd, lines 39–64 and 91–105.
   Omitted the polynomial-growth lemma and its additional import. -/

public section

open MeasureTheory Module
open scoped ENNReal

namespace TauCeti

variable {V F : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For `2s > dim V` the function `(1 + ‖x‖ ^ 2) ^ (-s / 2)` is square integrable. -/
theorem memLp_rpow_neg_one_add_norm_sq [NormedSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {s : ℝ} (hs : (finrank ℝ V : ℝ) < 2 * s) :
    MemLp (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 μ := by
  have hc : Continuous fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2) :=
    (by fun_prop : Continuous fun x : V => 1 + ‖x‖ ^ 2).rpow_const fun x =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hc.aestronglyMeasurable]
  convert (integrable_rpow_neg_one_add_norm_sq (μ := μ) hs).lintegral_lt_top using 2
  funext x
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_mul hpos.le]
  ring_nf

/-- **The `L¹` norm is bounded by a weighted `L²` norm.** For every `s` and every function `v`,
`‖v‖₁ ≤ ‖(1 + ‖·‖ ^ 2) ^ (-s / 2)‖₂ ‖(1 + ‖·‖ ^ 2) ^ (s / 2) v‖₂`. The first factor is finite
when `2s > dim V` (`TauCeti.memLp_rpow_neg_one_add_norm_sq`). -/
theorem eLpNorm_one_le_eLpNorm_rpow_neg_one_add_norm_sq_mul_eLpNorm_one_add_norm_sq_rpow_smul
    (μ : Measure V) (s : ℝ) (v : V → F) :
    eLpNorm v 1 μ ≤ eLpNorm (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) 2 μ *
      eLpNorm (fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) • v x) 2 μ := by
  have h : v = (fun x : V => (1 + ‖x‖ ^ 2) ^ (-s / 2)) •
      fun x => (1 + ‖x‖ ^ 2) ^ (s / 2) • v x := by
    funext x
    rw [Pi.smul_apply', smul_smul, one_add_norm_sq_rpow_neg_mul_rpow, one_smul]
  conv_lhs => rw [h]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos one_pos

end TauCeti
