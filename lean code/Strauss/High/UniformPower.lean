module

public import Strauss.High.PowerSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convergence of the nonlinear term on compact time intervals, with the same weight at every index. -/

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
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}


theorem uniform_error {X : Type*} [NormedAddCommGroup X] {F : ℕ → ℝ → X} {y : ℝ → X}
    {e : ℕ → ℝ → ℝ} (hA : 0 ≤ A)
    (hl : TendstoUniformlyOn F y atTop (Icc 0 T))
    (hh : ∀ j t, t ∈ Icc 0 T → ‖F j t - y t‖ ≤ 1 → ‖e j t‖ ≤ A * ‖F j t - y t‖) :
    TendstoUniformlyOn e (fun _ => 0) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  have h : 0 < min 1 (δ / (A+1)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hl _ h] with j hj
  intro t ht
  have hjt := hj t ht
  rw [dist_comm,dist_eq_norm,lt_min_iff] at hjt
  rw [dist_comm,dist_zero_right]
  refine (hh j t ht hjt.1.le).trans_lt ?_
  calc
    A * ‖F j t - y t‖ ≤ (A+1) * ‖F j t - y t‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < δ := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < A+1)).mp hjt.2

variable [Fact (1 ≤ ENNReal.ofReal p)]
variable {F : ℕ → ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
variable {y : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}

theorem uniform_weighted_power
    (hp' : 1 < p) (hW : Weak.IsWeight W)
    (hF : ∀ j, Weak.RepresentsOn p (Icc 0 T) (F j) (wseq j))
    (hU : Weak.RepresentsOn p (Icc 0 T) y U) (hy : ContinuousOn y (Icc 0 T))
    (hl : TendstoUniformlyOn F y atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun j t =>
      ∫ x, |W (t,x) * |wseq j (t,x)|^p - W (t,x) * |U (t,x)|^p|)
      (fun _ => 0) atTop (Icc 0 T) := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have hp₀ := zero_lt_one.trans hp'
  have hC : 0 ≤ p * (1+R+R)^(p-1) := by positivity
  refine uniform_error hC hl ?_
  intro j t ht hj
  have hy' : ‖y t‖ ≤ R := (hB t ht).trans (le_max_left _ _)
  have hf : ‖F j t‖ ≤ 1+R := (norm_le_norm_sub_add _ (y t)).trans (add_le_add hj hy')
  have h := weighted_power_on_slice hp' hW ht.1 (hF j t ht).symm (hU t ht).symm
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (add_le_add hf hy')
    (sub_nonneg.mpr hp'.le)) hp₀.le

end Strauss.High.Grid
end
