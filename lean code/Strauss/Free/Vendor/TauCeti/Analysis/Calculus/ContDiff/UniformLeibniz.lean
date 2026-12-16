-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/- Isolated Lean 4.36 trial. Only the lemmas at lines 166–178, 217–225, 966–1000 of
TauCeti/Analysis/Calculus/ContDiff/Bounds.lean at bc7cb2e1 are retained.
Other imports and declarations have been omitted. -/
public section

section Compact
open Set
open scoped NNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H]

/-- On a compact subset `K` of `s`, the derivatives within `s` of order at most `n` of a map that
is `C^n` on `s` are bounded by a single constant. -/
theorem ContDiffOn.exists_bound_iteratedFDerivWithin {u : E → F} {s K : Set E} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u s) (hs : UniqueDiffOn 𝕜 s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ A, ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDerivWithin 𝕜 i u s z‖ ≤ A := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun z ↦ ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin 𝕜 i u s z‖)
    (continuousOn_finsetSum _ fun i hi ↦
      ((hu.continuousOn_iteratedFDerivWithin (by exact_mod_cast Finset.mem_range_succ_iff.mp hi)
        hs).mono hKs).norm)
  refine ⟨A, fun i hi z hz ↦ ((Finset.single_le_sum (f := fun i ↦ ‖iteratedFDerivWithin 𝕜 i u s z‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_range_succ_iff.mpr hi)).trans (le_abs_self _)).trans ?_⟩
  simpa only [Real.norm_eq_abs] using hA z hz

/-- On a compact subset `K` of an open set `s`, the derivatives of order at most `n` of a map that
is `C^n` on `s` are bounded by a single nonnegative constant. -/
theorem ContDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen {u : E → F} {s K : Set E} {n : ℕ}
    (hu : ContDiffOn 𝕜 n u s) (hs : IsOpen s) (hK : IsCompact K) (hKs : K ⊆ s) :
    ∃ A, 0 ≤ A ∧ ∀ i ≤ n, ∀ z ∈ K, ‖iteratedFDeriv 𝕜 i u z‖ ≤ A := by
  obtain ⟨A, hA⟩ := hu.exists_bound_iteratedFDerivWithin hs.uniqueDiffOn hK hKs
  refine ⟨max A 0, le_max_right _ _, fun i hi z hz ↦ ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen i hs (hKs hz)]
  exact (hA i hi z hz).trans (le_max_left _ _)

end Compact

namespace TauCeti

open Set Filter
open scoped Topology ContDiff

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The Leibniz bound `norm_iteratedFDeriv_smul_le` at a point of an open set on which both
factors are smooth. -/
theorem norm_iteratedFDeriv_smul_le_of_isOpen {𝕜' : Type*} [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
    [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {U : Set E} (hU : IsOpen U) {c : E → 𝕜'}
    {f : E → F} {N : ℕ∞ω} (hc : ContDiffOn 𝕜 N c U) (hf : ContDiffOn 𝕜 N f U) {x : E}
    (hx : x ∈ U) {k : ℕ} (hk : k ≤ N) :
    ‖iteratedFDeriv 𝕜 k (fun z ↦ c z • f z) x‖ ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv 𝕜 i c x‖ * ‖iteratedFDeriv 𝕜 (k - i) f x‖ := by
  have h := norm_iteratedFDerivWithin_smul_le hc hf hU.uniqueDiffOn hx hk
  rw [iteratedFDerivWithin_of_isOpen k hU hx] at h
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [iteratedFDerivWithin_of_isOpen i hU hx, iteratedFDerivWithin_of_isOpen _ hU hx]

/-- **Leibniz bound from uniform bounds at a point.** If `c` and `f` are `C^N` on an open set
containing `x`, and their derivatives of order at most `N` at `x` are bounded by `A` and `B`, then
every derivative of order `i ≤ N` of `z ↦ c z • f z` at `x` is at most `2 ^ N * A * B`. -/
theorem norm_iteratedFDeriv_smul_le_of_uniform_bounds {𝕜' : Type*} [NormedField 𝕜']
    [NormedAlgebra 𝕜 𝕜'] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F] {c : E → 𝕜'} {f : E → F}
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {N : ℕ} (hc : ContDiffOn 𝕜 N c U)
    (hf : ContDiffOn 𝕜 N f U) {A B : ℝ} (hcb : ∀ i ≤ N, ‖iteratedFDeriv 𝕜 i c x‖ ≤ A)
    (hfb : ∀ i ≤ N, ‖iteratedFDeriv 𝕜 i f x‖ ≤ B) (i : ℕ) (hi : i ≤ N) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ c y • f y) x‖ ≤ 2 ^ N * A * B := by
  have hA : 0 ≤ A := (norm_nonneg _).trans (hcb 0 (Nat.zero_le _))
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfb 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le_of_isOpen hU hc hf hx (by exact_mod_cast hi)).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * A * B := by
      gcongr with k hk
      · exact hcb k ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)).trans hi)
      · exact hfb _ ((Nat.sub_le ..).trans hi)
    _ = 2 ^ i * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      exact_mod_cast Nat.sum_range_choose i
    _ ≤ _ := by gcongr; norm_num

end TauCeti
