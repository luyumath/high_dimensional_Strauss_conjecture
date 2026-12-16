module

public import Strauss.High.FirstSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The estimate for the L¹ distance from the initial supersolution, uniformly for 0 ≤ t ≤ T. -/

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

omit [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))] in
theorem distance_via_slice (hs : u.Supported r) (ht : 0 ≤ t)
    (hw : IsSupersolution p r w) (h₀ : IsSupersolution p r w₀) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤ (∫ x, ‖w (t,x) - u.inLp t x‖) +
      ∫ x, ‖w (t,x) - w₀ (t,x)‖ := by
  have hu := integrable_slice hp hs ht
  have hi : Integrable (fun x => w (t,x)) volume :=
    (slice_cont hw.regular.continuousOn ht).integrable_of_hasCompactSupport
      (slice_support hw.cone ht)
  have hstart : Integrable (fun x => w₀ (t,x)) volume :=
    (slice_cont h₀.regular.continuousOn ht).integrable_of_hasCompactSupport
      (slice_support h₀.cone ht)
  refine (integral_mono (hu.sub hstart).norm
    ((hi.sub hu).norm.add (hi.sub hstart).norm) ?_).trans_eq
    (integral_add (hi.sub hu).norm (hi.sub hstart).norm)
  intro x
  change ‖u.inLp t x - w₀ (t,x)‖ ≤ ‖w (t,x) - u.inLp t x‖ + ‖w (t,x) - w₀ (t,x)‖
  rw [norm_sub_rev (w (t,x)) (u.inLp t x)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem CorrectionSequence.ConvergesTo.first_distance (hl : s.ConvergesTo u)
    (hs : u.Supported r)
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (ht : t ∈ Icc 0 T) :
    sliceDistance t (fun x => w₀ (t,x)) u ≤
      ((3:ℝ)^p * C * Real.exp T * maxMass (total (excess p w₀))) / (cOne p c / 4) * σ^2 := by
  have he := ((hl.uniform_first hs T).tendsto_at ht).add_const
    (((3:ℝ)^p * C * Real.exp T * maxMass (total (excess p w₀))) / (cOne p c / 4) * σ^2)
  rw [zero_add] at he
  exact ge_of_tendsto he (Eventually.of_forall fun j =>
    (distance_via_slice hs ht.1 (s.valid j).upper s.initial).trans
      (add_le_add le_rfl (s.first_partial hσ hC hθ hθ' ht j)))

end Strauss.High.Grid
end
