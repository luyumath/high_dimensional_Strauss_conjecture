-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source F 9deec9e8707cd63f9074eb4aab6a6837646394c8. See SourceParts.csv.
/-
Copyright (c) 2026 Mario Ullrich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Ullrich
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/- Extracted from FunctionSpaces.Rd.Sobolev.GagliardoNirenbergSobolev, lines 44–56.
   Imports reduced to avoid the duplicate orthonormal basis lemma in TauCeti. -/
public section
open MeasureTheory Filter Topology
open scoped ENNReal

/-- **Fatou's lemma for `L_p` norms with convergent bounds**: if almost everywhere strongly
measurable `u_i` converge to `f` almost everywhere, `‖u_i‖_p ≤ B_i` for every `i` and `B_i → b`,
then `‖f‖_p ≤ b`. This extends Mathlib's `MeasureTheory.Lp.eLpNorm_le_of_ae_tendsto`, the case of
a constant bound, to convergent bounds. The proof is Mathlib's Fatou lemma
`MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm`, with `f` measurable as an almost everywhere
limit (Mathlib's `aestronglyMeasurable_of_tendsto_ae`). -/
theorem MeasureTheory.eLpNorm_le_of_ae_tendsto_of_tendsto {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞} {u : ℕ → α → E} {f : α → E}
    (hu : ∀ i, AEStronglyMeasurable (u i) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (f x))) {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 b)) (hle : ∀ i, eLpNorm (u i) p μ ≤ B i) : eLpNorm f p μ ≤ b :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hu f (aestronglyMeasurable_of_tendsto_ae atTop hu hlim)
    hlim).trans ((liminf_le_liminf (Eventually.of_forall hle)).trans_eq hB.liminf_eq)
