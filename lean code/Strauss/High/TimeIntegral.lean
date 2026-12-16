/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
The first result is adapted from TauCetiProject/TauCeti, commit
ad6103861cb942a2d428fa5809705027a3c65a73,
TauCeti/MeasureTheory/Integral/Bochner/Convergence.lean, lines 155–172.
Adjusted imports, namespace and Lean version. See LICENSE.TauCeti.
The second applies the same L¹ criterion as PaperLib's VectorSobolev.lean,
lines 1183–1194, with integrability supplied by the weak formulation.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Function Topology

namespace Strauss.High.Grid
namespace Reuse

/-- **Uniform convergence on a set of finite measure sends the lower integrals of the differences
to `0`.** If `f i → g` uniformly on a set `s` with `μ s ≠ ∞`, then
`∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ → 0`. This is `L¹` convergence on `s` when the differences
`f i - g` are almost everywhere strongly measurable; neither the set nor the functions need be
measurable. -/
theorem tendsto_setLIntegral_enorm_sub {α E ι : Type*}
    [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α} {s : Set α} {l : Filter ι}
    {f : ι → α → E} {g : α → E} (h : TendstoUniformlyOn f g l s) (hμs : μ s ≠ ∞) :
    Tendsto (fun i => ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hμs hε.ne'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h η (by exact_mod_cast hη)] with i hi
  calc ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ ≤ ∫⁻ _ in s, (η : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm'] using (hi x hx).le)
    _ = η * μ s := setLIntegral_const _ _
    _ ≤ ε := hηε.le

end Reuse

theorem integral_uniform_limit {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} {F : ℕ → α → ℝ} {g : α → ℝ}
    (hs : μ s ≠ ∞) (hF : ∀ j, IntegrableOn (F j) s μ) (hg : IntegrableOn g s μ)
    (hl : TendstoUniformlyOn F g atTop s) :
    Tendsto (fun j => ∫ t in s, F j t ∂μ) atTop (𝓝 (∫ t in s, g t ∂μ)) :=
  tendsto_integral_of_L1 g hg.aestronglyMeasurable (Eventually.of_forall hF)
    (Reuse.tendsto_setLIntegral_enorm_sub hl hs)

end Strauss.High.Grid
end
