/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.TauCeti.
Authors: The Tau Ceti contributors

Adapted from TauCetiProject/TauCeti at ad6103861cb942a2d428fa5809705027a3c65a73,
TauCeti/Analysis/InnerProductSpace/Laplacian/Cutoff.lean, lines 44–85.
Here θ is already fixed. We use PDEAtlas's coordinate Laplacian and
dilation identities, and take a strictly positive common bound.
-/
module

public import Strauss.High.UniformPatch
public import PDE.FDeriv.Laplacian.Continuity
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Derivative bounds for the fixed cutoff in Section 3.3. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {κ : ℝ}

theorem theta_derivatives (n : ℕ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ x : Space n,
      (∀ i : Fin n, |PDE.partialDeriv i (spaceCut hκ R) x| ≤ C/R) ∧
      |PDE.laplacian (spaceCut hκ R) x| ≤ C/R^2 := by
  let b := theta (n := n) hκ
  have hb : ContDiff ℝ ∞ (⇑b) := b.contDiff
  obtain ⟨C₁, hC₁⟩ := (hb.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have h₂ : ContDiff ℝ 2 (⇑b) := hb.of_le (by norm_num)
  obtain ⟨C₂, hC₂⟩ := h₂.continuous_coordinate_laplacian.bounded_above_of_compact_support
    b.hasCompactSupport.coordinate_laplacian
  let C := |C₁| + |C₂| + 1
  have hl : C₁ ≤ C := by unfold C; linarith [le_abs_self C₁, abs_nonneg C₂]
  have hr : C₂ ≤ C := by unfold C; linarith [le_abs_self C₂, abs_nonneg C₁]
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro R hR x
  have he : spaceCut (n := n) hκ R = fun y => b (R⁻¹ • y) := rfl
  rw [he]
  constructor
  · intro i
    rw [PDE.partialDeriv_comp_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hR),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left ((PDE.norm_partialDeriv_le_norm_fderiv i _ _).trans
      ((hC₁ _).trans hl)) (inv_pos.mpr hR).le
  · rw [PDE.laplacian_comp_smul, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _),
      div_eq_inv_mul, inv_pow]
    exact mul_le_mul_of_nonneg_left ((hC₂ _).trans hr) (by positivity)

end Strauss.High.Grid
end
