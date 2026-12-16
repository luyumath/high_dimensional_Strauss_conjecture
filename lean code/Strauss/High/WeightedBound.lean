module

public import Strauss.High.WeightedSeries
public import Strauss.High.UniformBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The constant in (1.6) is chosen before the size of the data and the sequence parameter. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ} {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal (q p hp))]

theorem WeightedCorrectionSequence.ConvergesTo.norm_bounds
    {s : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀}
    (hl : s.ConvergesTo u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hD : 0 ≤ D) (hε : 0 < ε)
    (hM : maxMass (total (weightedExcess p (weight a b) w₀)) ≤ D * ε^p)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0)
    (hε' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfree : ∀ t ∈ Icc 0 T, ∀ x, ‖V (t,x)‖ ≤ B)
    (hW : ∀ t ∈ Icc 0 T, ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A * ε^p)
    (hW' : ∀ i, ∀ t ∈ Icc 0 T, ∀ x,
      ‖forwardD (coordinateVector i) w₀ (t,x) - ε * forwardD (coordinateVector i) V (t,x)‖ ≤
        A * ε^p)
    (ht : t ∈ Icc 0 T) :
    ‖u.inLp t‖ ≤ (seriesFactor p p ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T +
        (A+B) * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/p)) * ε ∧
    ‖spacetimeDerivative u t - ε • classicalDerivative (q p hp) V t‖ ≤
      (((n : ℝ)+1) * (seriesFactor p (q p hp) ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T +
        A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1 / q p hp))) * ε^(p / q p hp) := by
  obtain ⟨h₁,h₂⟩ := hl.sum_limits ha hb hσ hC hθ hθ' hD hε.le hM ht.1 ht.2
  constructor
  · rw [add_mul]
    exact (norm_le_norm_sub_add _ (sliceLp p w₀ t)).trans
      (add_le_add h₁ (weighted_start_position s.initial hp hε hε' hA hB ht (hfree t ht) (hW t ht)))
  · rw [mul_assoc]
    apply vectorLp_sub_le
    intro i
    rw [add_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t) _).trans
      (add_le_add (h₂ i) (weighted_start_derivative s.initial hV hsV hε hε' hA ht i (hW' i t ht)))

theorem weighted_uniform_bound (ha : 0 ≤ a) (hb : 0 ≤ b) (hp' : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal (q p hp'))]
    (hC : 0 < C) (hθ : 0 < cOne p c / 4) (hθ' : cOne p c / 4 < 1)
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε σ : ℝ} {w₀ : ℝ × Space n → ℝ}
      {s : WeightedCorrectionSequence p hp' (weight a b) r σ c C w₀} {u : Weak.SolutionCurve n p (q p hp')},
      0 < ε → ε ≤ 1 → 0 < σ → s.ConvergesTo u →
      maxMass (total (weightedExcess p (weight a b) w₀)) ≤ D * ε^p →
      (∀ t ∈ Icc 0 T, ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A * ε^p) →
      (∀ i, ∀ t ∈ Icc 0 T, ∀ x,
        ‖forwardD (coordinateVector i) w₀ (t,x) - ε * forwardD (coordinateVector i) V (t,x)‖ ≤
          A * ε^p) →
      sSup ((fun t => ‖u.inLp t‖^p + ‖spacetimeDerivative u t - ε • classicalDerivative (q p hp') V t‖^(q p hp')) ''
        Icc 0 T) ≤ K * ε^p := by
  obtain ⟨B,hB,hfree⟩ := wave_bound hV.continuousOn hsV T
  have hC' := mul_pos (inv_pos.mpr (minimumWeight_mem (R := r) ha hb hT).1) hC
  let X := seriesFactor p p ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T +
        (A+B) * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/p)
  let Y := ((n : ℝ)+1) * (seriesFactor p (q p hp') ((minimumWeight a b r T)⁻¹ * C) D (1 - cOne p c / 4) T +
        A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1 / q p hp'))
  have hp₀ := zero_lt_one.trans hp'
  have hq₀ := zero_lt_one.trans (q_bounds hp').1
  have hρ := sub_nonneg.mpr hθ'.le
  have hρ' := sub_lt_self 1 hθ
  have hX : 0 ≤ X := add_nonneg (seriesFactor_nonneg hC' hD hρ hρ' hp₀)
    (mul_nonneg (add_nonneg hA hB) (Real.rpow_nonneg measureReal_nonneg _))
  have hY : 0 ≤ Y := mul_nonneg (by positivity)
    (add_nonneg (seriesFactor_nonneg hC' hD hρ hρ' hq₀)
      (mul_nonneg hA (Real.rpow_nonneg measureReal_nonneg _)))
  refine ⟨X^p + Y^(q p hp') + 1,by positivity,?_⟩
  intro ε σ w₀ s u hε hε' hσ hl hM hW hW'
  apply csSup_le ((nonempty_Icc.mpr hT).image _)
  rintro _ ⟨t,ht,rfl⟩
  have h := hl.norm_bounds ha hb hσ hC hθ hθ' hD hε hM hV hsV hε' hA hB hfree hW hW' ht
  exact (powers_add hp₀ hq₀ (norm_nonneg _) (norm_nonneg _) hX hY hε.le h).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg hε.le _))

end Strauss.High.Grid
end
