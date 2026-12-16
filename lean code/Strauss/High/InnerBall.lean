module

public import Strauss.High.LevelRegion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! The strictly positive distance from an inner ball to the exterior of a test ball. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {y z : Space n} {ρ d : ℝ}

theorem inner_ball_gap (hn : 0 < n) (hd : 0 < d) (hs : ball z d ⊆ ball y ρ) :
    d/2 ≤ sInf (Set.image2 dist (closure (ball z (d/2))) (ball y ρ)ᶜ) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have hr : 0 < ρ := nonempty_ball.mp ((nonempty_ball.mpr hd).mono hs)
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := y)).mpr hr.le
  have hv' : v ∈ (ball y ρ)ᶜ :=
    fun h => (mem_ball.mp h).ne (mem_sphere.mp hv)
  have hD : (closure (ball z (d/2))).Nonempty :=
    ⟨z,subset_closure (mem_ball_self (half_pos hd))⟩
  refine le_csInf (hD.image2 (show ((ball y ρ)ᶜ).Nonempty from ⟨v,hv'⟩)) ?_
  rintro _ ⟨x,hx,v,hv,rfl⟩
  have hx' := mem_closedBall.mp (closure_ball_subset_closedBall hx)
  have hvz : d ≤ dist v z := le_of_not_gt fun hl => hv (hs (mem_ball.mpr hl))
  have h := hvz.trans (dist_triangle v x z)
  rw [dist_comm v x] at h
  linarith only [h,hx']

theorem exists_inner_ball (hn : 0 < n) {f : Space n → ℝ} (hf : Continuous f)
    (hB : (ball y ρ ∩ {x | 0 < f x}).Nonempty) :
    ∃ (z : Space n) (d : ℝ), 0 < d ∧ closure (ball z d) ⊆ ball y ρ ∧
      0 < sInf (Set.image2 dist (closure (ball z d)) (ball y ρ)ᶜ) ∧
      ∃ v ∈ closure (ball z d), 0 < f v ∧ IsMinOn f (closure (ball z d)) v := by
  obtain ⟨z,hz⟩ := hB
  have ho : IsOpen (ball y ρ ∩ {x | 0 < f x}) :=
    isOpen_ball.inter (isOpen_lt continuous_const hf)
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  have hc : closure (ball z (d/2)) ⊆ ball z d :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hd))
  have hD : (closure (ball z (d/2))).Nonempty :=
    ⟨z,subset_closure (mem_ball_self (half_pos hd))⟩
  obtain ⟨v,hv,hmin⟩ := isCompact_closure_ball.exists_isMinOn hD hf.continuousOn
  have hsub := hs.trans inter_subset_left
  exact ⟨z,d/2,half_pos hd,hc.trans hsub,(half_pos hd).trans_le (inner_ball_gap hn hd hsub),
    v,hv,(hs (hc hv)).2,hmin⟩

end Strauss.High.Grid
end
