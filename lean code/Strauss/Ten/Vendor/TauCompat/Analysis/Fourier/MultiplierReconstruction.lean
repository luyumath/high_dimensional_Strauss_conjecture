-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
-- Modified from TauCeti bc7cb2e1eadb2c76f818a520eb6957b25df51b1f TauCeti/Analysis/Fourier/L2Multiplier/Basic.lean (568c5e53cd7f4cbbcce2ff88e4462bb82d541f17).
-- Lines 586-623. Adjusted imports and the 4.36 name of the L-infinity norm bound.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Strauss.Ten.Vendor.TauCompat.Wave436.Analysis.Fourier.L2Multiplier
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Norm

public section
open scoped ENNReal Topology

open FourierTransform ContinuousLinearMap Filter

namespace MeasureTheory.Lp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

/-- **Approximate identities among multipliers.** If the symbols `m i` are eventually bounded
almost everywhere by a constant along a countably generated filter `l` and tend to `1` almost
everywhere along `l`, then `T_{m i} f → f` in `L²` along `l` for every `f ∈ L²`. -/
theorem tendsto_fourierMultiplierCLM_apply_self {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {m : ι → Lp ℂ ∞ (volume : Measure E)} {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ᵐ ξ, ‖m i ξ‖ ≤ C) (hm : ∀ᵐ ξ, Tendsto (fun i ↦ m i ξ) l (𝓝 1))
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun i ↦ fourierMultiplierCLM F (m i) f) l (𝓝 f) := by
  have hC' : ∀ᶠ i in l, ‖m i‖ ≤ max C 0 := hC.mono fun i hi ↦
    Lp.norm_top_le_of_ae_bound (le_max_right C 0) (hi.mono fun ξ hξ ↦ hξ.trans (le_max_left C 0))
  have h1 : MemLp (fun _ : E ↦ (1 : ℂ)) ∞ volume := memLp_top_const 1
  have h := tendsto_fourierMultiplierCLM_apply (F := F) (m₀ := h1.toLp _) hC'
    (by filter_upwards [hm, h1.coeFn_toLp] with ξ h₁ h₂; rwa [h₂]) f
  rwa [fourierMultiplierCLM_of_ae_eq_const h1.coeFn_toLp, one_smul, id_apply] at h

/-- If the partial sums `∑_{i ∈ t N} ψᵢ` of symbols are uniformly bounded by `C` and converge
to `1` almost everywhere, then the partial sums `∑_{i ∈ t N} T_{m i} f` of the Fourier multipliers
with these symbols converge to `f` in `L²` for every `f ∈ L²`. -/
theorem tendsto_sum_fourierMultiplierCLM_of_tendsto {ι : Type*}
    {ψ : ι → E → ℂ} {m : ι → Lp ℂ ∞ (volume : Measure E)}
    (hm : ∀ i, m i =ᵐ[volume] ψ i) (t : ℕ → Finset ι) {C : ℝ}
    (hle : ∀ N ξ, ‖∑ i ∈ t N, ψ i ξ‖ ≤ C)
    (hlim : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun N ↦ ∑ i ∈ t N, ψ i ξ) atTop (𝓝 1))
    (f : Lp F 2 (volume : Measure E)) :
    Tendsto (fun N ↦ ∑ i ∈ t N, fourierMultiplierCLM F (m i) f) atTop (𝓝 f) := by
  -- The partial sums are the multipliers with the symbols `∑_{i ∈ t N} ψᵢ`.
  have hae : ∀ᵐ ξ ∂(volume : Measure E), ∀ N, (∑ i ∈ t N, m i) ξ = ∑ i ∈ t N, ψ i ξ := by
    refine ae_all_iff.2 fun N ↦ ?_
    filter_upwards [coeFn_fun_finsetSum (t N) m, (eventually_all_finset (t N)).2 fun i _ ↦ hm i]
      with ξ h₁ h₂
    rw [h₁]
    exact Finset.sum_congr rfl fun i hi ↦ h₂ i hi
  have h := tendsto_fourierMultiplierCLM_apply_self (F := F) (l := atTop)
    (m := fun N ↦ ∑ i ∈ t N, m i) (C := C) (Eventually.of_forall fun N ↦ by
      filter_upwards [hae] with ξ hξ
      rw [hξ N]
      exact hle N ξ) (by filter_upwards [hae, hlim] with ξ h₁ h₂; simpa only [h₁] using h₂) f
  simpa only [fourierMultiplierCLM_sum, FunLike.coe_sum, Finset.sum_apply] using h

end MeasureTheory.Lp
