-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T bc7cb2e1eadb2c76f818a520eb6957b25df51b1f. See SourceParts.csv.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/- Extracted from TauCeti.Analysis.InnerProductSpace.PiL2, commit bc7cb2e1. -/
@[expose] public section
namespace EuclideanSpace

/-- The coordinates of the point `x + (t - xᵢ) eᵢ`: the `i`-th one is `t`, the others are
those of `x`. -/
theorem add_sub_smul_single_apply {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    (x : EuclideanSpace 𝕜 ι) (i j : ι) (t : 𝕜) :
    (x + (t - x i) • EuclideanSpace.single i (1 : 𝕜)) j = if j = i then t else x j := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- The point with `i`-th coordinate `t` and other coordinates `y` is obtained from the point with
`i`-th coordinate `s` and the same other coordinates by moving along the `i`-th axis. -/
theorem toLp_insertNth_eq_add_sub_smul_single {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (i : Fin (n + 1))
    (s t : 𝕜) (y : Fin n → 𝕜) :
    (WithLp.toLp 2 (i.insertNth t y) : EuclideanSpace 𝕜 (Fin (n + 1))) =
      WithLp.toLp 2 (i.insertNth s y) +
        (t - (WithLp.toLp 2 (i.insertNth s y) : EuclideanSpace 𝕜 (Fin (n + 1))) i) •
          EuclideanSpace.single i 1 := by
  ext j
  rw [add_sub_smul_single_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h
    simp

end EuclideanSpace
