-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T36 d91980bdc255e6e50506be147ad9bcb88eb9fcc0. See SourceParts.csv.
-- Modified for co-import with Lean-FunctionSpaces and LintegralTwo on Lean 4.36.0.
-- Based on TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral (12c43bff345dd6ca02c1a12c23ef121162d0b7a5). Adjusted wave imports and renamed the shared L2 lemma.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Joint build: use the shared source pinned in vendor/SOURCES.tsv.
public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

public section

open MeasureTheory
open scoped ENNReal NNReal

variable {α ε : Type*} [MeasurableSpace α] {μ : Measure α} [TopologicalSpace ε] [ContinuousENorm ε]

namespace MeasureTheory

/-- An almost everywhere strongly measurable function is in `L²` exactly when the lower
integral of its squared extended norm is finite. -/
theorem AEStronglyMeasurable.memLp_two_iff_lintegral_enorm_sq_lt_top_tc436
    {ε : Type*} [TopologicalSpace ε] [ENorm ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  exact hf.memLp_two_iff_lintegral_enorm_sq_lt_top

end MeasureTheory
