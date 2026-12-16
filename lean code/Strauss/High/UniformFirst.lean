module

public import Strauss.High.RestrictedDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform convergence in L¹ on every finite time interval via the finite-measure restriction. -/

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

theorem CorrectionSequence.ConvergesTo.uniform_first (hl : s.ConvergesTo u)
    (hs : u.Supported r) (T : ℝ) :
    TendstoUniformlyOn (fun j t => ∫ x, ‖s.value j (t,x) - u.inLp t x‖)
      (fun _ => 0) atTop (Icc 0 T) := by
  let K := closedBall (0 : Space n) (T+r)
  have hK : volume K < ⊤ := (isCompact_closedBall _ _).measure_lt_top
  let A := Reuse.LpToL1RestrictCLM (𝕜 := ℝ) (F := ℝ)
    (p := ENNReal.ofReal p) (μ := volume) K hK
  have hu := A.uniformContinuous.comp_tendstoUniformlyOn (hl.position T)
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with j hj
  intro t ht
  have he := restricted_distance hK (sliceLp p (s.value j) t) (u.inLp t)
    (s.value_ae ht.1 p j) (EventuallyEq.refl _ _)
    (zero_outside hs ht ((s.valid j).upper.cone t ht.1))
  rw [he,dist_zero_left,Real.norm_of_nonneg dist_nonneg,dist_comm]
  exact hj t ht

end Strauss.High.Grid
end
