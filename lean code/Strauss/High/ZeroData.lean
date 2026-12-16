module

public import Strauss.High.FirstDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Consequences of a nonnegative starting supersolution positive at (1,0). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} {s : CorrectionSequence p hp r σ c C w₀}
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.nonnegative_nonzero (hl : s.ConvergesTo u)
    (hu : u.Regular)
    (hn : ∀ t : ℝ, 0 ≤ t → ∀ x : Space n, 0 ≤ w₀ (t,x))
    (hpos : 0 < w₀ (1,0)) :
    u.NonnegativeNonzero := by
  have he (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ x ∂volume, w₀ (t,x) ≤ u.inLp t x := by
    filter_upwards [hl.above_start hu ht,hu.repP t ht] with x hx hz
    exact hx.trans_eq hz
  refine ⟨fun t ht => (he t ht).mono fun x hx => (hn t ht x).trans hx,
    1,zero_le_one,?_⟩
  intro hu₀
  have hz : (fun x => w₀ (1,x)) =ᵐ[volume] (fun _ => (0:ℝ)) := by
    have h := he 1 zero_le_one
    rw [hu₀] at h
    filter_upwards [h, (Lp.coeFn_zero (E := ℝ) (p := ENNReal.ofReal p)
      (μ := (volume : Measure (Space n))))] with x hx hzero
    exact le_antisymm (hx.trans_eq hzero) (hn 1 zero_le_one x)
  have hc := slice_cont s.initial.regular.continuousOn (t := 1) zero_le_one
  have h := (Continuous.ae_eq_iff_eq volume hc (continuous_const (y := (0:ℝ)))).mp hz
  exact hpos.ne' (congrFun h 0)

end Strauss.High.Grid
end
