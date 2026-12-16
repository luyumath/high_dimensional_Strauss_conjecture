module

public import Strauss.High.BallBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounds on finite intervals obtained from the initial supersolution and the comparison with V. -/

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


theorem wave_bound (hV : ContinuousOn V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0) (T : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖V (t,x)‖ ≤ B := by
  have hK := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (0 : Space n) (T+r))
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hV.mono fun _ hy => hy.1.1)
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro t ht x
  by_cases hx : ‖x‖ ≤ T+r
  · exact (hB (t,x) ⟨ht,mem_closedBall.mpr ((dist_zero_right x).trans_le hx)⟩).trans
      (le_max_left _ _)
  · rw [hsV t ht.1 x ((add_le_add_left ht.2 r).trans_lt (lt_of_not_ge hx)),norm_zero]
    exact le_max_right _ _

theorem compare_powers (hp' : 1 < p) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ε^p ≤ ε ∧ ε^p ≤ ε^(p / q p hp') := by
  refine ⟨?_, Real.rpow_le_rpow_of_exponent_ge hε hε'
    (div_le_self (zero_lt_one.trans hp').le (q_bounds hp').1.le)⟩
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε' hp'.le

theorem start_position (hw : IsSupersolution p r w₀) (hp' : 1 < p)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : t ∈ Icc 0 T) (hb : ∀ x, ‖V (t,x)‖ ≤ B)
    (hW : ∀ x, ‖w₀ (t,x) - ε * V (t,x)‖ ≤ A * ε^p) :
    ‖sliceLp p w₀ t‖ ≤ ((A+B) * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/p)) * ε := by
  have h : 0 ≤ (A+B)*ε := by positivity
  rw [mul_right_comm (A+B)]
  refine class_bound (zero_lt_one.trans hp') h
    (sliceLp_ae hw.regular.continuousOn hw.cone ht.1 p) ?_ ?_
  · exact fun x hx => hw.cone _ ht.1 x ((add_le_add_left ht.2 r).trans_lt hx)
  intro x
  refine (norm_le_norm_sub_add _ (ε * V (t,x))).trans ?_
  rw [norm_mul, Real.norm_of_nonneg hε.le, add_mul, mul_comm B]
  exact add_le_add ((hW x).trans
    (mul_le_mul_of_nonneg_left (compare_powers hp' hε hε').1 hA))
    (mul_le_mul_of_nonneg_left (hb x) hε.le)

theorem start_derivative [Fact (1 ≤ ENNReal.ofReal (q p hp))]
    (hw : IsSupersolution p r w₀)
    (hV : ContDiffOn ℝ 1 V (forwardDomain n))
    (hsV : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0)
    (hε : 0 < ε) (hε' : ε ≤ 1) (hA : 0 ≤ A) (ht : t ∈ Icc 0 T)
    (i : Fin (n+1))
    (hW : ∀ x, ‖forwardD (coordinateVector i) w₀ (t,x) -
      ε * forwardD (coordinateVector i) V (t,x)‖ ≤ A * ε^p) :
    ‖sliceLp (q p hp) (forwardD (coordinateVector i) w₀) t -
      ε • sliceLp (q p hp) (forwardD (coordinateVector i) V) t‖ ≤
      (A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1 / q p hp)) * ε^(p / q p hp) := by
  have hc : ContDiffOn ℝ 1 w₀ (forwardDomain n) := hw.regular.of_le (by norm_num)
  rw [mul_right_comm A]
  refine comparison_on_ball (zero_lt_one.trans (q_bounds hp).1)
    (forwardD_continuous hc _) (forwardD_continuous hV _)
    (forwardD_cone hw.cone _) (forwardD_cone hsV _) ht.1 ht.2 (by positivity) ?_
  exact fun x => (hW x).trans (mul_le_mul_of_nonneg_left (compare_powers hp hε hε').2 hA)

end Strauss.High.Grid
end
