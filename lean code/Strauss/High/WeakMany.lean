module

public import Strauss.Joint.Comparison
public import Strauss.High.WeightedFromFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Theorem 1.1. Infinitely many global weak solutions for the prescribed data. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High

open Grid Strauss.Weak

/-- Theorem 1.1, with pairwise separation at time one. -/
theorem weakMany {n : ℕ} {p R : ℝ} (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hR : 0 < R) (f g : SpatialTest n) (hs : DataInBall f g R) :
    let h := one_lt_of_pConf_lt hp
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr h.le⟩
    letI : Fact (1 ≤ ENNReal.ofReal (q p h)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds h).1.le⟩
    ∃ (ε₀ : ℝ) (K : ℝ → ℝ), 0 < ε₀ ∧ (∀ T : ℝ, 0 < T → 0 < K T) ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ u : ℕ → Weak.SolutionCurve n p (q p h),
    (∀ i,
      WeakSolution p ε f g (fun _ => 1) (u i).value ∧
      (u i).Regular ∧ (u i).Supported R ∧ (u i).HasData ε f g ∧
      ContDiffOn ℝ 1 (u i).inLq time ∧ EqOn (derivWithin (u i).inLq time) (u i).velocity time ∧
      ((fun x : Space n => derivWithin (u i).inLq time 0 x) =ᵐ[volume] fun x => ε * g x) ∧
      ExactLp p (u i).value ∧
      (∀ T : ℝ, 0 < T →
        sSup ((fun t => ‖(u i).inLp t‖^p +
          ‖spacetimeDerivative (u i) t - ε • classicalDerivative (q p h) (comparisonWave f g) t‖^(q p h)) ''
          Icc 0 T) ≤ K T * ε^p) ∧
      (f = 0 → g = 0 → (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value := by
  have hs₀ : tsupport f ⊆ ball (0 : Space n) R := fun _ h => hs (Or.inl h)
  have hs₁ : tsupport g ⊆ ball (0 : Space n) R := fun _ h => hs (Or.inr h)
  exact many_of_free_formula hn hp hR hs₀ hs₁
    (comparisonWave_c2 f g) (comparisonWave_equation f g)
    (comparisonWave_initial f g) (comparisonWave_velocity f g)
    (comparisonWave_cone (by omega) f g) (fun t _ => comparisonWave_formula f g t)

end Strauss.High
end
