module

public import Strauss.High.JetCancellation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds in terms of the Lipschitz constant and the absolute first moments. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {ρ : Space n → ℝ} {j : ℕ} {T : ℝ}

open scoped NNReal
variable {L : ℝ≥0}

def jetMoment (ρ : Space n → ℝ) : ℝ := ∫ y, |ρ y| * ‖y‖

theorem jetMoment_nonneg (ρ : Space n → ℝ) : 0 ≤ jetMoment ρ :=
  integral_nonneg fun y => mul_nonneg (abs_nonneg _) (norm_nonneg y)

theorem jetMoment_integrable (hρ : Continuous ρ) (hc : HasCompactSupport ρ) :
    Integrable (fun y => |ρ y| * ‖y‖) :=
  (hρ.abs.mul continuous_norm).integrable_of_hasCompactSupport
    (hc.abs.mul_right (f' := fun y => ‖y‖))

theorem jetProfile_sub (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hm : (∫ y, ρ y) = 0) (hG : Continuous G) (t : ℝ) (x : Space n) :
    (∫ y, ρ y * G (x - t • y)) = ∫ y, ρ y * (G (x - t • y) - G x) := by
  have hi : Integrable (fun y => ρ y * G (x - t • y)) :=
    (hρ.mul (show Continuous (fun y => G (x - t • y)) by fun_prop)
      ).integrable_of_hasCompactSupport (hc.mul_right (f' := fun y => G (x - t • y)))
  simp only [mul_sub]
  rw [integral_sub hi ((hρ.integrable_of_hasCompactSupport hc).mul_const _),
    integral_mul_const, hm, zero_mul, sub_zero]

theorem jetProfile_bound (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (hm : (∫ y, ρ y) = 0) (hG : LipschitzWith L G) (ht : 0 ≤ t) (x : Space n) :
    |∫ y, ρ y * G (x - t • y)| ≤ t * ((L : ℝ) * jetMoment ρ) := by
  rw [jetProfile_sub hρ hc hm hG.continuous, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((jetMoment_integrable hρ hc).const_mul (t * (L : ℝ))) (ae_of_all _ ?_)).trans ?_
  · intro y
    have h := hG.dist_le_mul (x - t • y) x
    rw [dist_eq_norm, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs t, abs_of_nonneg ht] at h
    rw [norm_mul, Real.norm_eq_abs (ρ y)]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul, mul_assoc]
    exact le_rfl

theorem jetConv_bound (hρ : ContDiff ℝ ∞ ρ) (hs : ∀ y, 1/2 < ‖y‖ → ρ y = 0)
    (hm : (∫ y, ρ y) = 0) (j : ℕ) (hG : LipschitzWith L G) (hz : 0 < z.1) :
    |jetConv ρ j G z| ≤ (z.1⁻¹)^j * (z.1 * ((L : ℝ) * jetMoment ρ)) := by
  rw [show jetConv ρ j G z = _ from jetConv_rescale ρ j G hz z.2, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hz.le) j)]
  exact mul_le_mul_of_nonneg_left
    (jetProfile_bound hρ.continuous (jetProfile_compact hs) hm hG hz.le _) (by positivity)

theorem jetAverage_first_bound (hG : LipschitzWith L G) (hz : 0 < z.1) (v : ℝ × Space n) :
    |fderiv ℝ (jetAverage G) z v| ≤ L * jetMoment (jetNext jetRho 0 v) := by
  rw [jetAverage_diff hG.continuous hz]
  have h := jetConv_bound (jetNext_smooth (jetRho_smooth n) 0 v)
    (jetNext_outside (fun _ h => jetRho_zero h.le) _ _) (jetNext_first_zero v) 1 hG hz
  rwa [pow_one, inv_mul_cancel_left₀ hz.ne'] at h

theorem jetAverage_second_bound (hG : LipschitzWith L G) (hz : 0 < z.1)
    (v w : ℝ × Space n) :
    z.1 * |fderiv ℝ (fun a => fderiv ℝ (jetAverage G) a v) z w| ≤
      L * jetMoment (jetNext (jetNext jetRho 0 v) 1 w) := by
  rw [jetAverage_second hG.continuous hz]
  have h := jetConv_bound (jetNext_smooth (jetNext_smooth (jetRho_smooth n) 0 v) 1 w)
    (jetNext_outside (jetNext_outside (fun _ h => jetRho_zero h.le) _ _) _ _)
    (jetNext_second_zero v w) 2 hG hz
  refine (mul_le_mul_of_nonneg_left h hz.le).trans_eq ?_
  rw [sq, mul_assoc (z.1⁻¹), inv_mul_cancel_left₀ hz.ne', mul_inv_cancel_left₀ hz.ne']

end Strauss.High.Grid
end
