module

public import Strauss.High.BaseComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real powers in the perturbation of the base wave, for all p > 1. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem barrier_times_power (hp : 1 < p) {A v φ ψ : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hψ : 0 ≤ ψ) (hφ : φ = t^2*ψ)
    (hv : |v| ≤ A*(1+t)^(-alpha p hp)) :
    φ*|v|^(p-1) ≤ A^(p-1)*ψ := by
  have hr : 0 ≤ p-1 := sub_nonneg.mpr hp.le
  have hu : 0 < 1+t := by positivity
  have hpow := Real.rpow_le_rpow (abs_nonneg _) hv hr
  have he : -alpha p hp * (p-1) = -(2:ℝ) := by linarith only [alpha_mul_p hp]
  rw [Real.mul_rpow hA (by positivity), ← Real.rpow_mul hu.le, he, Real.rpow_neg hu.le,
    Real.rpow_ofNat] at hpow
  have hratio : t^2 / (1+t)^2 ≤ 1 := by
    rw [div_le_one (by positivity : 0 < (1+t)^2)]
    nlinarith
  rw [hφ]
  calc
    _ ≤ t^2*ψ*(A^(p-1)*((1+t)^2)⁻¹) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = A^(p-1)*ψ*(t^2/(1+t)^2) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hratio

theorem sum_power_bound {v d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r) :
    (|v+d|+|v|)^r ≤ 3^r*(|v|^r+d^r) := by
  have h₀ : 0 ≤ |v| := abs_nonneg _
  have hsum : |v+d|+|v| ≤ 3*max |v| d := by
    have h := abs_add_le v d
    rw [abs_of_nonneg hd] at h
    linarith only [h,le_max_left |v| d,le_max_right |v| d]
  refine (Real.rpow_le_rpow (by positivity) hsum hr).trans ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity), Real.rpow_max h₀ hd hr]
  exact mul_le_mul_of_nonneg_left
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
    (by positivity)

theorem positive_increment (hp : 1 < p) (v : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    |(|v+d|^p) - (|v|^p)| ≤ p*3^(p-1)*(d*|v|^(p-1)+d^p) := by
  have hp₀ : 0 < p := by linarith
  have h := Reuse.abs_rpow_sub_abs_rpow_le hp.le (v+d) v
  rw [add_sub_cancel_left, abs_of_nonneg hd] at h
  refine h.trans (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_power_bound (v := v) hd (sub_nonneg.mpr hp.le)) hp₀.le) hd) ?_)
  rw [cutoff_pow_split hd hp]
  exact le_of_eq (by ring)

end Strauss.High.Grid
end
