module

public import Strauss.High

public section
open Strauss Strauss.High Strauss.High.Grid MeasureTheory Set
open scoped ContDiff

-- A downstream use of (1.6). On the closed half-line the supremum bounds
-- each time slice, since the quantity in the supremum is continuous.
theorem Strauss.Checks.boundOnSlice {n : ℕ} {p b R T ε K : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal b)]
    (hn : 11 ≤ n) (hp : 0 < p) (hb : 0 < b) (hR : 0 < R)
    (f g : SpatialTest n) (hs : DataInBall f g R)
    (u : Weak.SolutionCurve n p b) (hu : u.Regular)
    (hK : sSup ((fun t => ‖u.inLp t‖^p +
      ‖spacetimeDerivative u t - ε • classicalDerivative b (comparisonWave f g) t‖^b) ''
      Icc 0 T) ≤ K * ε^p) (t : ℝ) (ht : t ∈ Icc 0 T) :
    ‖u.inLp t‖^p + ‖spacetimeDerivative u t - ε • classicalDerivative b (comparisonWave f g) t‖^b
      ≤ K * ε^p := by
  have sub : Icc 0 T ⊆ time := fun _ h => h.1
  have hv (i : Fin (n+1)) : ContinuousOn (component u i) time := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hu.continuousVelocity
    · exact hu.continuousGradient j
  have hd : ContinuousOn (spacetimeDerivative u) (Icc 0 T) := by
    unfold spacetimeDerivative vectorLp
    exact continuousOn_finsetSum _ fun i _ =>
      (axisLp (ENNReal.ofReal b) i).continuous.comp_continuousOn ((hv i).mono sub)
  have hw : ContinuousOn (classicalDerivative b (comparisonWave f g)) (Icc 0 T) := by
    have hw₁ : ContDiffOn ℝ 1 (comparisonWave f g) (forwardDomain n) :=
      (comparisonWave_c2 f g).of_le (by norm_num)
    have hc := comparisonWave_support (by omega) f g R hR hs
    unfold classicalDerivative vectorLp
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (axisLp (ENNReal.ofReal b) i).continuous.comp_continuousOn
      (sliceLp_continuousOn (forwardD_continuous hw₁ _) (forwardD_cone hc _) T)
  have hE : ContinuousOn (fun s => ‖u.inLp s‖^p +
      ‖spacetimeDerivative u s - ε • classicalDerivative b (comparisonWave f g) s‖^b) (Icc 0 T) :=
    ((hu.continuousP.mono sub).norm.rpow_const fun _ _ => Or.inr hp.le).add
      ((hd.sub (hw.const_smul ε)).norm.rpow_const fun _ _ => Or.inr hb.le)
  exact (le_csSup (isCompact_Icc.image_of_continuousOn hE).bddAbove
    (mem_image_of_mem _ ht)).trans hK
