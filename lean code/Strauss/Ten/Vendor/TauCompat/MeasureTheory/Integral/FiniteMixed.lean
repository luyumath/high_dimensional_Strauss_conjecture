-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e TauCeti/MeasureTheory/Function/LpSeminorm/MixedNorm.lean (ffa25ae712d3b033cfbda1c2b1558e3852d2b55d).
-- Only the finite Lp(lt) inequality for t ≤ p, lines 46-88. Adjusted imports.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Strauss.Ten.Vendor.TauCompat.Wave436.MeasureTheory.Function.Lp.LIntegralRpow

public section

open MeasureTheory Finset
open scoped ENNReal

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Minkowski's inequality in `Lᵖ(ℓᵗ)` below the diagonal.** For `0 < t` with `t ≤ p`, the `Lᵖ`
norm of the pointwise `ℓᵗ` norm of finitely many functions is at most the `ℓᵗ` norm of their `Lᵖ`
norms: `‖(∑ᵢ fᵢ ^ t) ^ (1 / t)‖ₚ ≤ (∑ᵢ ‖fᵢ‖ₚ ^ t) ^ (1 / t)`. -/
theorem eLpNorm_rpow_sum_rpow_le (s : Finset ι) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞}
    (htp : ENNReal.ofReal t ≤ p) :
    eLpNorm (fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)) p μ ≤
      (∑ i ∈ s, eLpNorm (f i) p μ ^ t) ^ (1 / t) := by
  have ht0 : ENNReal.ofReal t ≠ 0 := by simpa using ht
  have hp : p / ENNReal.ofReal t * ENNReal.ofReal t = p :=
    ENNReal.div_mul_cancel ht0 ENNReal.ofReal_ne_top
  have hp1 : 1 ≤ p / ENNReal.ofReal t := by
    rwa [ENNReal.le_div_iff_mul_le (.inl ht0) (.inl ENNReal.ofReal_ne_top), one_mul]
  set F := fun x ↦ (∑ i ∈ s, f i x ^ t) ^ (1 / t)
  have hF : AEStronglyMeasurable F μ :=
    ((Finset.aemeasurable_fun_sum s fun i hi ↦ (hf i hi).pow_const t).pow_const _)
      |>.aestronglyMeasurable
  -- The `t`-th power of the left side is the `L^{p / t}` norm of `∑ᵢ fᵢ ^ t`.
  have hpow (g : α → ℝ≥0∞) (hg : AEStronglyMeasurable g μ) :
      eLpNorm (fun x ↦ g x ^ t) (p / ENNReal.ofReal t) μ = eLpNorm g p μ ^ t := by
    simpa only [eNorm_eq_self, hp] using eLpNorm_eNorm_rpow g hg ht (p := p / ENNReal.ofReal t)
  have hsum : eLpNorm F p μ ^ t ≤ ∑ i ∈ s, eLpNorm (f i) p μ ^ t := by
    calc eLpNorm F p μ ^ t = eLpNorm (∑ i ∈ s, fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := by
          rw [← hpow F hF]
          congr 1
          ext x
          simp only [F, Finset.sum_apply, ← ENNReal.rpow_mul, one_div_mul_cancel ht.ne',
            ENNReal.rpow_one]
      _ ≤ ∑ i ∈ s, eLpNorm (fun x ↦ f i x ^ t) (p / ENNReal.ofReal t) μ := eLpNorm_sum_le hp1
      _ = ∑ i ∈ s, eLpNorm (f i) p μ ^ t :=
          sum_congr rfl fun i hi ↦ hpow _ (hf i hi).aestronglyMeasurable
  calc eLpNorm F p μ = (eLpNorm F p μ ^ t) ^ (1 / t) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel ht.ne', ENNReal.rpow_one]
    _ ≤ _ := by gcongr

end TauCeti
