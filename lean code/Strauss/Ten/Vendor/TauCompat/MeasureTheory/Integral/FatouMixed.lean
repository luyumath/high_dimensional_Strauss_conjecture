-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e TauCeti/MeasureTheory/Function/LpSeminorm/Lintegral.lean (10147a95f1a47bb2c5bcdd04bb54efb2a8203a93).
-- Only Fatou for ENNReal functions, lines 204-236. Separate file to avoid a name clash.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Strauss.Ten.Vendor.TauCompat.Wave436.MeasureTheory.Function.LpSeminorm.Lintegral

public section
open Filter Topology
open scoped ENNReal
namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Fatou's lemma for the `Lᵖ` seminorm.** If functions `h n` with values in `[0, ∞]` converge
almost everywhere to `H`, then `‖H‖_q ≤ liminf ‖h n‖_q`, for every exponent `q`. -/
theorem eLpNorm_le_liminf_eLpNorm_of_ae_tendsto {q : ℝ≥0∞} {h : ℕ → α → ℝ≥0∞} {H : α → ℝ≥0∞}
    (hh : ∀ n, AEMeasurable (h n) μ) (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ h n x) atTop (𝓝 (H x))) :
    eLpNorm H q μ ≤ liminf (fun n ↦ eLpNorm (h n) q μ) atTop := by
  have hH : AEMeasurable H μ := aemeasurable_of_tendsto_metrizable_ae' hh hlim
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [eLpNorm_exponent_zero hH.aestronglyMeasurable]
  rcases eq_or_ne q ∞ with rfl | hq
  · rw [eLpNorm_exponent_top hH.aestronglyMeasurable]
    have hbd : ∀ᵐ x ∂μ, ∀ n, h n x ≤ eLpNorm (h n) ∞ μ := ae_all_iff.2 fun n ↦ by
      simpa only [eLpNorm_exponent_top (hh n).aestronglyMeasurable, eNorm_eq_self] using
        ae_le_eLpNormEssSup (f := h n) (μ := μ)
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [hlim, hbd] with x hx hb
    rw [eNorm_eq_self, ← hx.liminf_eq]
    exact liminf_le_liminf (.of_forall hb)
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
  have hpow {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
      ∫⁻ x, f x ^ q.toReal ∂μ = eLpNorm f q μ ^ q.toReal := by
    simpa only [eNorm_eq_self] using
      lintegral_rpow_enorm_eq_eLpNorm_rpow hq0 hq hf.aestronglyMeasurable
  have hmono : Monotone fun t : ℝ≥0∞ ↦ t ^ q.toReal := fun _ _ hst ↦ ENNReal.rpow_le_rpow hst hq'.le
  rw [← ENNReal.rpow_le_rpow_iff hq', ← hpow hH,
    hmono.map_liminf_of_continuousAt _ (ENNReal.continuous_rpow_const.continuousAt)]
  calc ∫⁻ x, H x ^ q.toReal ∂μ = ∫⁻ x, liminf (fun n ↦ h n x ^ q.toReal) atTop ∂μ :=
        lintegral_congr_ae (hlim.mono fun x hx ↦
          ((ENNReal.continuous_rpow_const.tendsto _).comp hx).liminf_eq.symm)
    _ ≤ liminf (fun n ↦ ∫⁻ x, h n x ^ q.toReal ∂μ) atTop :=
        lintegral_liminf_le' fun n ↦ (hh n).pow_const _
    _ = _ := by simp only [hpow (hh _), Function.comp_def]

end MeasureTheory
