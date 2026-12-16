module

public import Strauss.High.ComparisonWave
public import PDE.Hyperbolic.Classical.MovingBallTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The support assertion of Section 2.2 for the comparison field. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open WaveEquation.Fourier
open scoped SchwartzMap
variable {n : ℕ} {f g : SpatialTest n} {t : ℝ} {x : Space n}
open PDE.Common

def realProfile (f : SpatialTest n) : 𝓢(Space n, ℝ) :=
  f.hasCompactSupport.toSchwartzMap f.contDiff

theorem comparisonWave_coords (f g : SpatialTest n) (t : ℝ) (x : Space n) :
    comparisonWave f g (t,x) = realSolution (realProfile f) (realProfile g) (timeSpaceCons t x) := by
  change _ = Complex.reCLM (cauchySolution _ _
    (timeSpaceContinuousLinearEquiv n ((timeSpaceContinuousLinearEquiv n).symm (t,x))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

theorem comparisonWave_support (hn : 0 < n) (f g : SpatialTest n) (b : ℝ) (_hb : 0 < b)
    (hs : tsupport f ∪ tsupport g ⊆ ball (0 : Space n) b)
    (t : ℝ) (ht : 0 ≤ t) (x : Space n) (hx : t+b < ‖x‖) :
    comparisonWave f g (t,x) = 0 := by
  let hdim : Fact (0 < n) := ⟨hn⟩
  have hbase (y : Space n) (hy : y ∈ closedBall x (t-0)) :
      y ∉ tsupport f ∪ tsupport g := by
    intro hy'
    have h₁ : dist x y ≤ t := by simpa only [sub_zero, mem_closedBall, dist_comm] using hy
    have h₂ : dist y 0 < b := hs hy'
    have h₃ := dist_triangle x y 0
    rw [dist_zero_right x] at h₃
    linarith
  rw [comparisonWave_coords]
  refine WaveEquation.eq_zero_on_closed_backwardCone
    (contDiff_two_realSolution (realProfile f) (realProfile g)) x (a := 0) (T := t)
    (fun s _ y _ => waveOperator_realSolution _ _ _) ?_ ?_ t ⟨ht,le_rfl⟩ x (by simp)
  · intro y hy
    rw [realSolution_initial_position]
    exact image_eq_zero_of_notMem_tsupport (f := ⇑f) (fun h => hbase y hy (Or.inl h))
  · intro y hy
    rw [partialDeriv_realSolution_initial_velocity]
    exact image_eq_zero_of_notMem_tsupport (f := ⇑g) (fun h => hbase y hy (Or.inr h))

end Strauss.High.Grid
end
