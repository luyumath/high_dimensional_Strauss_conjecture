module

public import Strauss.High.AnnulusCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At most two adjacent closed annuli can contain a given frequency radius. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem annulus_nearby (hs : 0 ≤ s) {i j : ℤ}
    (hi : (2:ℝ)^(-i)*s ∈ tsupport annulusCut)
    (hj : (2:ℝ)^(-j)*s ∈ tsupport annulusCut) :
    j ≤ i+1 := by
  have hu := (annulusCut_tsupport hi).2
  have hl := (annulusCut_tsupport hj).1
  by_contra! h
  have hpow := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show (2:ℤ) + -j ≤ -i by omega)
  rw [zpow_add₀ (by norm_num), show (2:ℝ)^(2:ℤ) = 4 by norm_num] at hpow
  linarith only [hu,hl,mul_le_mul_of_nonneg_right hpow hs]

theorem annulus_overlap (hs : 0 ≤ s) :
    ∃ i : ℤ, ∀ j : ℤ, (2:ℝ)^(-j)*s ∈ tsupport annulusCut → j = i ∨ j = i+1 := by
  by_cases h : ∃ j : ℤ, (2:ℝ)^(-j)*s ∈ tsupport annulusCut
  · obtain ⟨j,hj⟩ := h
    by_cases hp : (2:ℝ)^(-(j-1))*s ∈ tsupport annulusCut
    · refine ⟨j-1,fun l hl => ?_⟩
      have := annulus_nearby hs hp hl
      have := annulus_nearby hs hl hj
      omega
    · refine ⟨j, fun l hl => ?_⟩
      have hlo := annulus_nearby hs hl hj
      have hhi := annulus_nearby hs hj hl
      have hn : l ≠ j-1 := fun he => hp (he ▸ hl)
      omega
  exact ⟨0, fun j hj => (h ⟨j,hj⟩).elim⟩

end Strauss.High.Grid
end
