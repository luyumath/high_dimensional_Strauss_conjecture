module

public import Strauss.High.DataBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant in (1.6) is common to all small parameters and all correction sequences satisfying the starting estimates. -/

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


variable [Fact (1 ≤ ENNReal.ofReal p)]

theorem uniform_bound (hp' : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (q p hp'))]
    (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε σ : ℝ} {w₀ : ℝ × Space n → ℝ}
      {s : CorrectionSequence p hp' r σ c C w₀} {u : Weak.SolutionCurve n p (q p hp')},
      0 < ε → ε ≤ 1 → 0 < σ → s.ConvergesTo u →
      maxMass (total (excess p w₀)) ≤ D * ε^p →
      (∀ t ∈ Icc 0 T, ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A * ε^p) →
      (∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w₀ (t,x) - ε * forwardD (coordinateVector i) V (t,x)‖ ≤
          A * ε^p) →
      sSup ((fun t => ‖u.inLp t‖^p + ‖spacetimeDerivative u t - ε • classicalDerivative (q p hp') V t‖^(q p hp')) ''
        Icc 0 T) ≤ K * ε^p := by
  obtain ⟨B,hB,hb⟩ := wave_bound hV.continuousOn hsV T
  let X := seriesFactor p p C D (1 - cOne p c / 4) T +
        (A+B) * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/p)
  let Y := ((n : ℝ)+1) * (seriesFactor p (q p hp') C D (1 - cOne p c / 4) T +
        A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1 / q p hp'))
  have hp₀ := zero_lt_one.trans hp'
  have hq₀ := zero_lt_one.trans (q_bounds hp').1
  have hρ := sub_nonneg.mpr hθ'.le
  have hρ' := sub_lt_self 1 hθ
  have hX : 0 ≤ X := add_nonneg (seriesFactor_nonneg hC hD hρ hρ' hp₀)
    (mul_nonneg (add_nonneg hA hB) (Real.rpow_nonneg measureReal_nonneg _))
  have hY : 0 ≤ Y := mul_nonneg (by positivity)
    (add_nonneg (seriesFactor_nonneg hC hD hρ hρ' hq₀)
      (mul_nonneg hA (Real.rpow_nonneg measureReal_nonneg _)))
  refine ⟨X^p + Y^(q p hp') + 1,by positivity,?_⟩
  intro ε σ w₀ s u hε hε' hσ hl hM hW hW'
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t,ht,rfl⟩
  have h := hl.norm_bounds hσ hC hθ hθ' hD hε hM hV hsV hε' hA hB hb hW hW' ht
  exact (powers_add hp₀ hq₀ (norm_nonneg _) (norm_nonneg _) hX hY hε.le h).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hε.le _))

end Strauss.High.Grid
end
