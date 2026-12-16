module

public import Strauss.High.JetAtZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Difference quotients of the correction and of each first derivative at time zero. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {u : ℝ × Space n → ℝ} {v w : ℝ × Space n}
open scoped NNReal
variable {L : ℝ≥0}

theorem jetAdjust_value_error (hG : LipschitzWith L G) (hz : 0 < z.1) (ht : z.1 < 1) :
    |jetAdjust G z| ≤ z.1 * (z.1 * ((|G z.2| + (L : ℝ)) / 2)) := by
  have h := jetAverage_approx hG hz.le z.2
  change |jetAverage G z - G z.2| ≤ _ at h
  have hb : |jetAverage G z| ≤ |G z.2| + (L : ℝ) := by
    have ha := abs_sub_le (jetAverage G z) (G z.2) 0
    simp only [sub_zero] at ha
    linarith [mul_le_of_le_one_right L.coe_nonneg ht.le]
  rw [jetAdjust, jetCut_one ht.le, mul_one, abs_mul, abs_of_nonneg (by positivity : 0 ≤ z.1^2/2)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ z.1^2/2)).trans_eq (by ring)

theorem jetAdjust_first_error (hG : LipschitzWith L G) (hz : 0 < z.1) (ht : z.1 < 1)
    (v : ℝ × Space n) :
    |forwardD v (jetAdjust G) z - z.1 * (v.1 * G z.2)| ≤
      z.1 * (z.1 * (|v.1| * L + L * jetMoment (jetNext jetRho 0 v) / 2)) := by
  have ha := jetAverage_approx hG hz.le z.2
  change |jetAverage G z - G z.2| ≤ _ at ha
  have hd := jetAverage_first_bound hG hz v
  rw [jetAdjust_first hG.continuous hz ht, add_sub_right_comm, ← mul_assoc z.1 v.1,
    ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul z.1, abs_of_pos hz, abs_mul (z.1^2 / 2),
    abs_of_nonneg (by positivity : 0 ≤ z.1^2/2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ z.1 * |v.1|))
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ z.1^2/2))).trans_eq (by ring)

theorem jetAdjust_hasFDeriv_initial (hG : LipschitzWith L G) (x : Space n) :
    HasFDerivWithinAt (jetAdjust G) (0 : (ℝ × Space n) →L[ℝ] ℝ) (forwardDomain n) (0,x) := by
  have hb : Continuous (fun y => (|G y| + (L : ℝ)) / 2) :=
    (hG.continuous.abs.add continuous_const).div_const _
  have h := jet_hasFDeriv_initial (jetAdjust_initial G) (continuous_const (y := (0:ℝ))) hb
    (fun z hz ht => by simpa only [mul_zero, sub_zero] using jetAdjust_value_error hG hz ht) x
  simpa using h

theorem jetAdjust_initialD (hG : LipschitzWith L G) (x : Space n) (v : ℝ × Space n) :
    forwardD v (jetAdjust G) (0,x) = 0 := by
  rw [forwardD, (jetAdjust_hasFDeriv_initial hG x).fderivWithin
    (forward_unique n _ (show (0:ℝ) ≤ 0 from le_rfl))]
  rfl

theorem jetAdjust_hasFDeriv_initialD (hG : LipschitzWith L G) (x : Space n)
    (v : ℝ × Space n) :
    HasFDerivWithinAt (forwardD v (jetAdjust G))
      ((v.1 * G x) • ContinuousLinearMap.fst ℝ ℝ (Space n)) (forwardDomain n) (0,x) :=
  jet_hasFDeriv_initial (fun y => jetAdjust_initialD hG y v)
    (continuous_const.mul hG.continuous) continuous_const
    (fun _ hz ht => jetAdjust_first_error hG hz ht v) x

theorem jetAdjust_initialDD (hG : LipschitzWith L G) (x : Space n)
    (v w : ℝ × Space n) :
    forwardD w (forwardD v (jetAdjust G)) (0,x) = v.1 * w.1 * G x := by
  rw [jet_eval_initial (jetAdjust_hasFDeriv_initialD hG x v)]
  ring

end Strauss.High.Grid
end
