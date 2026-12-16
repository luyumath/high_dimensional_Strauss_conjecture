/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted for Lean v4.36.0. The three proofs were extracted from
https://github.com/TauCetiProject/TauCeti/tree/ad6103861cb942a2d428fa5809705027a3c65a73/TauCeti/MeasureTheory/Integral
Lebesgue/BiUnion.lean, lines 45–51, and Bochner/BoundedOverlap.lean, lines 68–112.
Combined into one file with reduced imports and project-local namespaces.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public section

open Finset Set MeasureTheory
open scoped ENNReal NNReal

namespace Strauss.High.Reuse

section
variable {α β : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The Lebesgue integral over a finite union is at most the sum of the integrals over the sets. -/
theorem lintegral_biUnion_finset_le (s : Finset β) (t : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁻ a in ⋃ b ∈ s, t b, f a ∂μ ≤ ∑ b ∈ s, ∫⁻ a in t b, f a ∂μ := by
  rw [← iUnion_subtype (· ∈ s) fun b ↦ t b]
  refine (lintegral_iUnion_le _ _).trans_eq ?_
  rw [tsum_fintype]
  exact Finset.sum_coe_sort s fun b ↦ ∫⁻ a in t b, f a ∂μ

end

open Classical in
/-- The sum of the integrals over a finite indexed family of sets of multiplicity at most `K`
is bounded by `K` times the full integral. The multiplicity bound need only hold almost
everywhere, and distinct indices may specify the same set. -/
theorem sum_setIntegral_le_of_card_filter_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : 0 ≤ᵐ[μ] f)
    (s : Finset ι) (W : ι → Set α) (hW : ∀ i ∈ s, MeasurableSet (W i)) (K : ℕ)
    (hK : ∀ᵐ x ∂μ, ((s.filter fun i ↦ x ∈ W i).card) ≤ K) :
    ∑ i ∈ s, (∫ x in W i, f x ∂μ) ≤ K * ∫ x, f x ∂μ := by
  classical
  calc
    _ = ∑ i ∈ s, ∫ x, (W i).indicator f x ∂μ :=
      Finset.sum_congr rfl fun i hi ↦ (integral_indicator (hW i hi)).symm
    _ = ∫ x, ∑ i ∈ s, (W i).indicator f x ∂μ :=
      (integral_finsetSum s fun i hi ↦ hf.indicator (hW i hi)).symm
    _ ≤ ∫ x, (K : ℝ) * f x ∂μ := by
      refine integral_mono_ae (integrable_finsetSum _ fun i hi ↦ hf.indicator (hW i hi))
        (hf.const_mul _) ?_
      filter_upwards [hK, hf₀] with x hx hx₀
      simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) hx₀
    _ = _ := integral_const_mul _ _

/-- **Integrals over a finite cover.** If a set `s` is covered by finitely many sets `t i`, `f` is
integrable on each `t i` and nonnegative almost everywhere on their union, then
`∫_s f ≤ ∑ᵢ ∫_{t i} f`. The sets need not be disjoint or measurable. -/
theorem setIntegral_le_sum_setIntegral_of_subset_biUnion {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {s : Set α} {I : Finset ι} {t : ι → Set α}
    (hst : s ⊆ ⋃ i ∈ I, t i) (hf : ∀ i ∈ I, IntegrableOn f (t i) μ)
    (hf₀ : ∀ᵐ x ∂μ.restrict (⋃ i ∈ I, t i), 0 ≤ f x) :
    ∫ x in s, f x ∂μ ≤ ∑ i ∈ I, ∫ x in t i, f x ∂μ := by
  have hU : IntegrableOn f (⋃ i ∈ I, t i) μ := integrableOn_finset_iUnion.2 hf
  have hf₀' : ∀ i ∈ I, 0 ≤ᵐ[μ.restrict (t i)] f := fun i hi =>
    ae_restrict_of_ae_restrict_of_subset (fun x hx => Set.mem_iUnion₂.2 ⟨i, hi, hx⟩) hf₀
  calc ∫ x in s, f x ∂μ ≤ ∫ x in ⋃ i ∈ I, t i, f x ∂μ :=
        setIntegral_mono_set hU hf₀ (.of_forall hst)
    _ = (∫⁻ x in ⋃ i ∈ I, t i, ENNReal.ofReal (f x) ∂μ).toReal :=
        integral_eq_lintegral_of_nonneg_ae hf₀ hU.aestronglyMeasurable
    _ ≤ (∑ i ∈ I, ∫⁻ x in t i, ENNReal.ofReal (f x) ∂μ).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hf i hi).lintegral_lt_top.ne)
          (lintegral_biUnion_finset_le I t _)
    _ = ∑ i ∈ I, ∫ x in t i, f x ∂μ := by
        rw [ENNReal.toReal_sum fun i hi => (hf i hi).lintegral_lt_top.ne]
        exact Finset.sum_congr rfl fun i hi =>
          (integral_eq_lintegral_of_nonneg_ae (hf₀' i hi) (hf i hi).aestronglyMeasurable).symm

end Strauss.High.Reuse
