module

public import Strauss.High.ClassicalCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The prescribed compact set in Section 3.5 is defined using the initial error. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}

def levelRegion (E : ℝ × Space n → ℝ) (j : ℕ) : Set (ℝ × Space n) :=
  {y | y.1 ∈ Icc (1 / ((j : ℝ)+1)) ((j : ℝ)+1)} ∩ E ⁻¹' Ici (1 / ((j : ℝ)+1))

theorem levelRegion_norm (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0)
    {y : ℝ × Space n} (hy : y ∈ levelRegion E j) : ‖y.2‖ ≤ (j : ℝ)+1+r := by
  have hj : (0 : ℝ) < 1 / ((j : ℝ)+1) := by positivity
  have ht := hj.trans_le hy.1.1
  have he : 0 < E y := hj.trans_le hy.2
  have h : ‖y.2‖ ≤ y.1+r :=
    le_of_not_gt fun hx => he.ne' (hout y.1 ht.le y.2 hx)
  exact h.trans (add_le_add_left hy.1.2 r)

theorem levelRegion_compact (he : ContinuousOn E (forwardDomain n))
    (hout : ∀ t ≥ 0, ∀ x, t + r < ‖x‖ → E (t,x) = 0) (j : ℕ) :
    IsCompact (levelRegion E j) := by
  let I := Icc (1 / ((j : ℝ)+1)) ((j : ℝ)+1)
  let A := I ×ˢ closedBall (0 : Space n) ((j : ℝ)+1+r)
  have hA : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hc : ContinuousOn E A :=
    he.mono fun _ h => (show (0 : ℝ) ≤ 1 / ((j : ℝ)+1) by positivity).trans h.1.1
  have hEq : levelRegion E j = A ∩ E ⁻¹' Ici (1 / ((j : ℝ)+1)) := by
    ext y
    exact ⟨fun h => ⟨⟨h.1,mem_closedBall.mpr
      ((dist_zero_right _).trans_le (levelRegion_norm hout h))⟩,h.2⟩,
      fun h => ⟨h.1.1,h.2⟩⟩
  rw [hEq]
  exact hA.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hA.isClosed isClosed_Ici) inter_subset_left

theorem levelRegion_positive {F : ℝ × Space n → ℝ}
    (h : ∀ t ≥ 0, ∀ x, (2 : ℝ)^(-(j : ℝ)) * E (t,x) ≤ F (t,x)) :
    levelRegion E j ⊆ positive F := by
  intro y hy
  have hj : (0 : ℝ) < 1 / ((j : ℝ)+1) := by positivity
  have ht := hj.trans_le hy.1.1
  have ha := Real.rpow_pos_of_pos (show (0:ℝ) < 2 by norm_num) (-(j : ℝ))
  have hk : 1 / ((j : ℝ)+1) ≤ E y := hy.2
  exact ⟨ht,(mul_pos ha hj).trans_le
    ((mul_le_mul_of_nonneg_left hk ha.le).trans (h y.1 ht.le y.2))⟩

end Strauss.High.Grid
end
