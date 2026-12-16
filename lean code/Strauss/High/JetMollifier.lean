module

public import Strauss.High.ConeCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The time cutoff and the normalized mollifier with support strictly inside the unit ball. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}

def jetCut (t : ℝ) : ℝ := 1 - smoothCut 1 2 t

theorem jetCut_smooth : ContDiff ℝ ∞ jetCut :=
  contDiff_const.sub (smoothCut_smooth one_lt_two)

theorem jetCut_range (t : ℝ) : jetCut t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (smoothCut_le_one one_lt_two t),
    sub_le_self _ (smoothCut_nonneg _ _ _)⟩

theorem jetCut_one (ht : t ≤ 1) : jetCut t = 1 := by
  rw [jetCut, smoothCut_zero 2 ht, sub_zero]

theorem jetCut_zero (ht : 2 ≤ t) : jetCut t = 0 := by
  rw [jetCut, smoothCut_one one_lt_two ht, sub_self]

def jetBump (x : Space n) : ℝ := expNegInvGlue (1-4*‖x‖^2)

theorem jetBump_smooth (n : ℕ) : ContDiff ℝ ∞ (jetBump (n := n)) :=
  expNegInvGlue.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

theorem jetBump_zero (hx : 1/2 ≤ ‖x‖) : jetBump x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [sq_nonneg (‖x‖-1/2)])

theorem jetBump_support (n : ℕ) :
    tsupport (jetBump (n := n)) ⊆ closedBall (0 : Space n) (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (jetBump_zero h.le)

theorem jetBump_mass (n : ℕ) : 0 < ∫ x : Space n, jetBump x := by
  have hc : HasCompactSupport (jetBump (n := n)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (jetBump_support n)
  exact (jetBump_smooth n).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (x := 0) hc (fun _ => expNegInvGlue.nonneg _) (expNegInvGlue.pos_of_pos (by norm_num)).ne'

def jetRho (x : Space n) : ℝ := jetBump x / ∫ y : Space n, jetBump y

theorem jetRho_smooth (n : ℕ) : ContDiff ℝ ∞ (jetRho (n := n)) :=
  (jetBump_smooth n).div_const _

theorem jetRho_nonneg (x : Space n) : 0 ≤ jetRho x :=
  div_nonneg (expNegInvGlue.nonneg _) (jetBump_mass n).le

theorem jetRho_unit (n : ℕ) : (∫ x : Space n, jetRho x) = 1 := by
  unfold jetRho
  rw [integral_div, div_self (jetBump_mass n).ne']

theorem jetRho_zero (hx : 1/2 ≤ ‖x‖) : jetRho x = 0 := by
  rw [jetRho, jetBump_zero hx, zero_div]

theorem jetRho_support (n : ℕ) :
    tsupport (jetRho (n := n)) ⊆ closedBall (0 : Space n) (1/2) := by
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (jetRho_zero h.le)

theorem jetRho_inside (n : ℕ) :
    tsupport (jetRho (n := n)) ⊆ ball (0 : Space n) 1 :=
  (jetRho_support n).trans (closedBall_subset_ball (by norm_num))

theorem jetRho_compact (n : ℕ) : HasCompactSupport (jetRho (n := n)) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (jetRho_support n)

theorem jetRho_integrable (n : ℕ) :
    Integrable (jetRho (n := n)) volume :=
  (jetRho_smooth n).continuous.integrable_of_hasCompactSupport (jetRho_compact n)

end Strauss.High.Grid
end
