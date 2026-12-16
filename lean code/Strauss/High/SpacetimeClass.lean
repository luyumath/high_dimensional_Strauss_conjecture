module

public import Strauss.High.VectorClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spacetime derivatives of the limit and of the classical free wave as Lq classes. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}

def component {b : ℝ} (z : Weak.SolutionCurve n p b) (i : Fin (n+1)) :
    ℝ → Lp ℝ (ENNReal.ofReal b) (volume : Measure (Space n)) :=
  Fin.cases z.velocity z.gradient i

def spacetimeDerivative {b : ℝ} [Fact (1 ≤ ENNReal.ofReal b)]
    (z : Weak.SolutionCurve n p b) (t : ℝ) :
    Lp (Space (n+1)) (ENNReal.ofReal b) (volume : Measure (Space n)) :=
  vectorLp (fun i => component z i t)

def classicalDerivative (d : ℝ) [Fact (1 ≤ ENNReal.ofReal d)]
    (V : ℝ × Space n → ℝ) (t : ℝ) :
    Lp (Space (n+1)) (ENNReal.ofReal d) (volume : Measure (Space n)) :=
  vectorLp (fun i => sliceLp d (forwardD (coordinateVector i) V) t)

theorem classicalDerivative_ae [Fact (1 ≤ ENNReal.ofReal d)]
    (hc : ContDiffOn ℝ 1 V (forwardDomain n))
    (hs : ∀ s ≥ 0, ∀ x, s+r < ‖x‖ → V (s,x) = 0) (ht : 0 ≤ t) :
    ⇑(classicalDerivative d V t) =ᵐ[volume]
      fun x => (WithLp.toLp 2 (fun i => forwardD (coordinateVector i) V (t,x)) : Space (n+1)) := by
  have h (i : Fin (n+1)) := sliceLp_ae (forwardD_continuous hc (coordinateVector i))
    (forwardD_cone hs _) ht d
  refine (vectorLp_ae (fun i => sliceLp d (forwardD (coordinateVector i) V) t)).trans ?_
  filter_upwards [ae_all_iff.mpr h] with x hx
  exact congrArg (WithLp.toLp 2) (funext hx)

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.component_at
    {s : CorrectionSequence p hp r σ c C w₀}
    (hl : s.ConvergesTo u) (ht : 0 ≤ t) (i : Fin (n+1)) :
    Tendsto (fun j => sliceLp (q p hp) (forwardD (coordinateVector i) (s.value j)) t)
      atTop (𝓝 (component u i t)) := by
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  cases i using Fin.cases with
  | zero => exact (hl.first t).tendsto_at ht'
  | succ k => exact (hl.spatial k t).tendsto_at ht'

end Strauss.High.Grid
end
