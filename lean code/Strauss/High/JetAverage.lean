module

public import Strauss.High.JetMollifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The average at scale t and the quadratic correction in (initialadjust). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}

open scoped NNReal

def jetAverage (G : Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  ∫ y, jetRho y * G (z.2 - z.1 • y)

def jetAdjust (G : Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  z.1^2 / 2 * jetCut z.1 * jetAverage G z

theorem jetAverage_integrable (hG : Continuous G) (t : ℝ) (x : Space n) :
    Integrable (fun y : Space n => jetRho y * G (x - t • y)) := by
  have hc : Continuous (fun y : Space n => G (x - t • y)) :=
    by fun_prop
  exact ((jetRho_smooth n).continuous.mul hc).integrable_of_hasCompactSupport
    ((jetRho_compact n).mul_right (f' := fun y => G (x - t • y)))

theorem jetAverage_nonneg (hG : ∀ y, 0 ≤ G y) (z : ℝ × Space n) :
    0 ≤ jetAverage G z :=
  integral_nonneg fun y => mul_nonneg (jetRho_nonneg y) (hG _)

theorem jetAdjust_nonneg (hG : ∀ y, 0 ≤ G y) (z : ℝ × Space n) :
    0 ≤ jetAdjust G z :=
  mul_nonneg (mul_nonneg (by positivity) (jetCut_range _).1) (jetAverage_nonneg hG z)

theorem jetAdjust_initial (G : Space n → ℝ) (x : Space n) : jetAdjust G (0,x) = 0 := by
  simp [jetAdjust]

theorem jetAverage_outside (hG : ∀ y, b < ‖y‖ → G y = 0)
    (ht : 0 ≤ t) (hx : t + b < ‖x‖) : jetAverage G (t,x) = 0 := by
  unfold jetAverage
  have h : (fun y : Space n => jetRho y * G (x - t • y)) = 0 := by
    ext y
    by_cases hy : 1/2 ≤ ‖y‖
    · simp [jetRho_zero hy]
    have hxy := norm_sub_norm_le x (t • y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht] at hxy
    have hm := mul_le_of_le_one_right ht (show ‖y‖ ≤ 1 by linarith)
    simp [hG _ (show b < ‖x - t • y‖ by linarith)]
  simp only [h]
  exact integral_zero _ _

theorem jetAdjust_outside (hG : ∀ y, b < ‖y‖ → G y = 0)
    (ht : 0 ≤ t) (hx : 2 ≤ t ∨ t + b < ‖x‖) : jetAdjust G (t,x) = 0 := by
  rcases hx with ht' | hx'
  · simp [jetAdjust, jetCut_zero ht']
  · simp [jetAdjust, jetAverage_outside hG ht hx']

theorem jetAverage_sub (hG : Continuous G) (t : ℝ) (x : Space n) :
    jetAverage G (t,x) - G x = ∫ y, jetRho y * (G (x - t • y) - G x) := by
  simp only [mul_sub]
  rw [integral_sub (jetAverage_integrable hG t x) ((jetRho_integrable n).mul_const _),
    integral_mul_const, jetRho_unit, one_mul]
  rfl

theorem jetAverage_approx {L : ℝ≥0} (hG : LipschitzWith L G)
    (ht : 0 ≤ t) (x : Space n) :
    |jetAverage G (t,x) - G x| ≤ (L : ℝ) * t := by
  rw [jetAverage_sub hG.continuous, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((jetRho_integrable n).mul_const ((L : ℝ)*t)) (ae_of_all _ ?_)).trans ?_
  · intro y
    by_cases hy : 1/2 ≤ ‖y‖
    · simp [jetRho_zero hy]
    have h := hG.dist_le_mul (x - t • y) x
    rw [dist_eq_norm, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs t, abs_of_nonneg ht] at h
    rw [norm_mul, Real.norm_eq_abs (jetRho y), abs_of_nonneg (jetRho_nonneg y)]
    exact mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right ht (show ‖y‖ ≤ 1 by linarith)) L.coe_nonneg))
      (jetRho_nonneg y)
  · simp [integral_mul_const, jetRho_unit]

theorem jetAverage_initial (G : Space n → ℝ) (x : Space n) :
    jetAverage G (0,x) = G x := by
  simp [jetAverage, integral_mul_const, jetRho_unit]

end Strauss.High.Grid
end
