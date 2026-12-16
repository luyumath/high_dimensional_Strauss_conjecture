module

public import Strauss.High.JetFirstTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second derivative estimates and twice continuous differentiability up to the initial surface. -/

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

theorem jetAdjust_second_error (hG : LipschitzWith L G) (v w : ℝ × Space n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ × Space n, 0 < z.1 → z.1 < 1 →
      |forwardD w (forwardD v (jetAdjust G)) z - v.1 * w.1 * G z.2| ≤ z.1 * C := by
  let A := |v.1 * w.1| * (L : ℝ)
  let B := |v.1| * (L * jetMoment (jetNext jetRho 0 w))
  let D := |w.1| * (L * jetMoment (jetNext jetRho 0 v))
  let E := (L : ℝ) * jetMoment (jetNext (jetNext jetRho 0 v) 1 w) / 2
  refine ⟨A+B+D+E, ?_, ?_⟩
  · have h₁ := jetMoment_nonneg (jetNext jetRho 0 w)
    have h₂ := jetMoment_nonneg (jetNext jetRho 0 v)
    have h₃ := jetMoment_nonneg (jetNext (jetNext jetRho 0 v) 1 w)
    unfold A B D E
    positivity
  intro z hz ht
  have h₁ : |v.1 * w.1 * (jetAverage G z - G z.2)| ≤ z.1 * A := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (jetAverage_approx hG hz.le z.2)
      (abs_nonneg (v.1 * w.1))).trans_eq (by unfold A; ring)
  have h₂ : |z.1 * v.1 * fderiv ℝ (jetAverage G) z w| ≤ z.1 * B := by
    rw [abs_mul, abs_mul, abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (jetAverage_first_bound hG hz w)
      (by positivity : 0 ≤ z.1 * |v.1|)).trans_eq (by unfold B; ring)
  have h₃ : |z.1 * w.1 * fderiv ℝ (jetAverage G) z v| ≤ z.1 * D := by
    rw [abs_mul, abs_mul, abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (jetAverage_first_bound hG hz v)
      (by positivity : 0 ≤ z.1 * |w.1|)).trans_eq (by unfold D; ring)
  have h₄ : |z.1^2 / 2 * fderiv ℝ (fun a => fderiv ℝ (jetAverage G) a v) z w| ≤
      z.1 * E := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ z.1^2/2)]
    unfold E
    linear_combination z.1 / 2 * jetAverage_second_bound hG hz v w
  rw [jetAdjust_second hG.continuous hz ht, add_sub_right_comm, add_sub_right_comm,
    add_sub_right_comm, ← mul_sub, mul_add z.1, mul_add z.1, mul_add z.1]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)

theorem jetAdjust_interiorDD (hG : Continuous G) (hz : 0 < z.1) (v w : ℝ × Space n) :
    ContDiffAt ℝ ∞ (forwardD w (forwardD v (jetAdjust G))) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ (forwardD v (jetAdjust G))) z :=
    (jetAdjust_interiorD hG hz v).fderiv_right (by simp)
  refine (hd.clm_apply (contDiffAt_const (c := w))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hz)] with q hq
  exact forwardD_interior _ hq w

theorem jetAdjust_continuousDD (hG : LipschitzWith L G) (v w : ℝ × Space n) :
    ContinuousOn (forwardD w (forwardD v (jetAdjust G))) (forwardDomain n) := by
  rintro ⟨t,x⟩ ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h | h
  · subst t
    obtain ⟨C, _, he⟩ := jetAdjust_second_error hG v w
    exact jet_continuous_initial (fun y => jetAdjust_initialDD hG y v w)
      (continuous_const.mul hG.continuous) C he x
  exact (jetAdjust_interiorDD hG.continuous (z := (t,x)) h v w).continuousAt.continuousWithinAt

theorem jetAdjust_diffOn (hG : LipschitzWith L G) :
    DifferentiableOn ℝ (jetAdjust G) (forwardDomain n) := by
  rintro ⟨t,x⟩ ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h | h
  · subst t
    exact (jetAdjust_hasFDeriv_initial hG x).differentiableWithinAt
  exact ((jetAdjust_interior hG.continuous (z := (t,x)) h).differentiableAt
    (by simp)).differentiableWithinAt

theorem jetAdjust_diffOnD (hG : LipschitzWith L G) (v : ℝ × Space n) :
    DifferentiableOn ℝ (forwardD v (jetAdjust G)) (forwardDomain n) := by
  rintro ⟨t,x⟩ ht
  rcases (show 0 ≤ t from ht).eq_or_lt with h | h
  · subst t
    exact (jetAdjust_hasFDeriv_initialD hG x v).differentiableWithinAt
  exact ((jetAdjust_interiorD hG.continuous (z := (t,x)) h v).differentiableAt
    (by simp)).differentiableWithinAt

theorem jetAdjust_c2 (hG : LipschitzWith L G) :
    ContDiffOn ℝ 2 (jetAdjust G) (forwardDomain n) := by
  refine contDiffOn_succ_of_fderiv_apply (n := 1) (jetAdjust_diffOn hG) (by simp) ?_
  intro v
  refine contDiffOn_succ_of_fderiv_apply (n := 0) (jetAdjust_diffOnD hG v) (by simp) ?_
  intro w
  exact contDiffOn_zero.mpr (jetAdjust_continuousDD hG v w)

end Strauss.High.Grid
end
