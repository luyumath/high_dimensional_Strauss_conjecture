module

public import Strauss.High.FreeDecay
public import Strauss.High.ManyWithFreeWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 4.1 with only the common linear wave inputs remaining. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}


theorem many_of_free_formula (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hR : 0 < R) (hsf : tsupport f ⊆ ball (0 : Space n) R)
    (hsg : tsupport g ⊆ ball (0 : Space n) R)
    (hV : ContDiffOn ℝ 2 V (forwardDomain n))
    (hzero : ∀ t ≥ 0, ∀ x, forwardWave V (t,x) = 0)
    (hf : ∀ x, V (0,x) = f x) (hg : ∀ x, derivWithin (fun t => V (t,x)) time 0 = g x)
    (hs : ∀ b > 0, tsupport f ∪ tsupport g ⊆ ball (0 : Space n) b →
      ∀ t ≥ 0, ∀ x, t+b < ‖x‖ → V (t,x) = 0)
    (hv : ∀ t ≥ 0, ∀ x, inverseRadian (waveSpectrum (dataSpectrum f) (dataSpectrum g) t) x =
      (V (t,x) : ℂ)) :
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
          ‖spacetimeDerivative (u i) t - ε • classicalDerivative (q p h) V t‖^(q p h)) ''
          Icc 0 T) ≤ K T * ε^p) ∧
      (f = 0 → g = 0 → (u i).NonnegativeNonzero)) ∧
      ∀ i j, i ≠ j →
        0 < ‖(u i).inLp 1 - (u j).inLp 1‖ ∧
        ¬ (u i).value =ᵐ[spaceTimeMeasure n] (u j).value := by
  have hsR := hs R hR (union_subset hsf hsg)
  exact many_of_free_bounds hn hp hR hsf hsg hV hzero hf hg hs
    (free_decay_of_formula hn f g hsR hv) (zero_of_free_formula hv)

end Strauss.High.Grid
end
