module

public import Strauss.High.SumBounds
public import Strauss.High.StartComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds in the two norms and their powers for the limit of the corrections. -/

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


theorem powers_add {x y : ℝ} (hp' : 0 < p) (hd : 0 < d)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 ≤ A) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hxy : x ≤ A * ε ∧ y ≤ B * ε^(p/d)) :
    x^p + y^d ≤ (A^p + B^d) * ε^p := by
  refine (add_le_add (Real.rpow_le_rpow hx hxy.1 hp'.le)
    (Real.rpow_le_rpow hy hxy.2 hd.le)).trans_eq ?_
  rw [Real.mul_rpow hA hε, Real.mul_rpow hB (Real.rpow_nonneg hε _),
    ← Real.rpow_mul hε, div_mul_cancel₀ _ hd.ne', add_mul]

variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem CorrectionSequence.ConvergesTo.norm_bounds
    {s : CorrectionSequence p hp r σ c C w₀}
    (hl : s.ConvergesTo u)
    (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hD : 0 ≤ D) (hε : 0 < ε)
    (hM : maxMass (total (excess p w₀)) ≤ D * ε^p)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0)
    (hε' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ t ∈ Icc 0 T, ∀ x, ‖V (t,x)‖ ≤ B)
    (hW : ∀ t ∈ Icc 0 T, ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A * ε^p)
    (hW' : ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
      ‖forwardD (coordinateVector i) w₀ (t,x) - ε * forwardD (coordinateVector i) V (t,x)‖ ≤
        A * ε^p)
    (ht : t ∈ Icc 0 T) :
    ‖u.inLp t‖ ≤ (seriesFactor p p C D (1 - cOne p c / 4) T +
        (A+B) * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/p)) * ε ∧
    ‖spacetimeDerivative u t - ε • classicalDerivative (q p hp) V t‖ ≤
      (((n : ℝ)+1) * (seriesFactor p (q p hp) C D (1 - cOne p c / 4) T +
        A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1 / q p hp))) * ε^(p / q p hp) := by
  obtain ⟨h₁,h₂⟩ := hl.sum_limits hσ hC hθ hθ' hD hε.le hM ht.1 ht.2
  constructor
  · rw [add_mul]
    exact (norm_le_norm_sub_add _ (sliceLp p w₀ t)).trans
      (add_le_add h₁ (start_position s.initial hp hε hε' hA hB ht (hb t ht) (hW t ht)))
  · rw [mul_assoc]
    apply vectorLp_sub_le
    intro i
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t) _).trans
      (add_le_add (h₂ i) (start_derivative s.initial hV hsV hε hε' hA ht i (hW' i t ht)))

end Strauss.High.Grid
end
