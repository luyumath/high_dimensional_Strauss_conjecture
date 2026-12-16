/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Adapted from TauCetiProject/TauCeti at ad6103861cb942a2d428fa5809705027a3c65a73,
TauCeti/MeasureTheory/Integral/Bochner/Convergence.lean, lines 123–153.
Adjusted imports, namespace and Lean version. See LICENSE.TauCeti.
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal NNReal Function Topology

namespace Strauss.High.Grid
namespace Reuse

theorem tendsto_integral_smul_of_tendsto_lintegral_enorm_sub {α 𝕜 F ι : Type*}
    [MeasurableSpace α] [SeminormedRing 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {μ : Measure α} {s : Set α} {l : Filter ι}
    {c : α → 𝕜} {K : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖c x‖ ≤ K) (hcsupp : ∀ᵐ x ∂μ, x ∉ s → c x = 0)
    {a : ι → α → F} {b : α → F} (ha : ∀ᶠ i in l, Integrable (fun x => c x • a i x) μ)
    (hb : AEStronglyMeasurable (fun x => c x • b x) μ)
    (hab : Tendsto (fun i => ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, c x • a i x ∂μ) l (𝓝 (∫ x, c x • b x ∂μ)) := by
  refine tendsto_integral_of_L1 (fun x => c x • b x) hb ha ?_
  have hlim : Tendsto (fun i => ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hab
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  calc ∫⁻ x, ‖c x • a i x - c x • b x‖ₑ ∂μ
      ≤ ∫⁻ x, s.indicator (fun x => ENNReal.ofReal K * ‖a i x - b x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK, hcsupp] with x hxK hxsupp
        rw [← smul_sub]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs]
          refine eNorm_smul_le.trans ?_
          gcongr
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hxK
        · simp [Set.indicator_of_notMem hxs, hxsupp hxs]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal K * ‖a i x - b x‖ₑ ∂μ :=
        lintegral_indicator_le _ _
    _ = ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end Reuse

end Strauss.High.Grid
end
