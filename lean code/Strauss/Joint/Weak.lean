module

public import Strauss.Joint.Test
public import Strauss.Ten.WeakIdentity
import Strauss.Weak.Weights

/-! The real representative of Theorem 1.2 satisfies (1.3) in the common sense. -/

public section

open MeasureTheory Set
open scoped ContDiff

namespace Strauss.Ten

open Strauss.Free

theorem ForwardSolution.weakSolution {p : ℝ} {h₂ : 2 ≤ p} {h₃ : p ≤ 3}
    {C ε : ℝ} {f g : SpatialTest 10} {u : ℝ × Space 10 → ℝ} {U V : ℝ → L2 10}
    (hu : ForwardSolution p h₂ h₃ C ε (f := ⇑f) (g := ⇑g)
      f.contDiff f.hasCompactSupport g.contDiff g.hasCompactSupport u U V) :
    WeakSolution p ε f g (fun _ => 1) u := by
  obtain ⟨hm, hK, _, htest⟩ := hu.weak
  refine ⟨lt_of_lt_of_le one_lt_two h₂, Weak.isWeight_one 10,
    hm.comp measurable_subtype_coe, ?_, ?_⟩
  · intro T R _ _
    exact hK _ (isCompact_Icc.prod (isCompact_closedBall _ _))
  · intro ψ
    have h := (htest ψ ψ.contDiff ψ.hasCompactSupport).2.2
    simpa only [Weak.residual, Weak.initialPairing, one_mul, absPower,
      testBox_eq_wave, testDt_eq_dt] using h

end Strauss.Ten
