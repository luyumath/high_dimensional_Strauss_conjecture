module

public import Strauss.Weak.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An inner radius chosen from the two data before the small amplitude is fixed. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem initial_max_radius {K : Set (Space n)} (hK : IsCompact K) (hR : 0 < R)
    (hs : K ⊆ ball (0 : Space n) R) :
    ∃ r : ℝ, 0 ≤ r ∧ r < R ∧ ∀ x ∈ K, ‖x‖ ≤ r := by
  by_cases he : K.Nonempty
  · obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn he continuous_norm.continuousOn
    exact ⟨‖x‖, norm_nonneg _, mem_ball_zero_iff.mp (hs hx), fun _ hy => hmax hy⟩
  exact ⟨0, le_rfl, hR, fun x hx => (he ⟨x,hx⟩).elim⟩

theorem data_radius (hR : 0 < R) (hf : tsupport f ⊆ ball (0 : Space n) R)
    (hg : tsupport g ⊆ ball (0 : Space n) R) :
    ∃ b : ℝ, 0 < b ∧ b < R ∧ tsupport f ∪ tsupport g ⊆ ball (0 : Space n) b ∧
      (∀ x, b < ‖x‖ → f x = 0) ∧ (∀ x, b < ‖x‖ → g x = 0) := by
  obtain ⟨r,hr,hrR,hk⟩ := initial_max_radius
    ((show IsCompact (tsupport f) from f.hasCompactSupport).union g.hasCompactSupport) hR
    (union_subset hf hg)
  let b := (r+R)/2
  have h : ∀ y ∈ tsupport f ∪ tsupport g, ‖y‖ < b := by
    intro y hy
    unfold b
    linarith [hk y hy]
  refine ⟨b, by unfold b; linarith, by unfold b; linarith,
    fun y hy => mem_ball_zero_iff.mpr (h y hy), ?_, ?_⟩
  · exact fun y hy => image_eq_zero_of_notMem_tsupport fun h' => (h y (.inl h')).not_ge hy.le
  exact fun y hy => image_eq_zero_of_notMem_tsupport fun h' => (h y (.inr h')).not_ge hy.le

end Strauss.High.Grid
end
