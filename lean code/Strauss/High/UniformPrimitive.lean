module

public import Strauss.High.TimeSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Lq error of the time integral is at most the interval length times the uniform error. -/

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

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem primitive_bound {f g : ℝ → E'} (hf : ContinuousOn f (Icc 0 T))
    (hg : ContinuousOn g (Icc 0 T)) (hc : 0 ≤ c)
    (he : ∀ x ∈ Icc 0 T, dist (f x) (g x) ≤ c) (ht : t ∈ Icc 0 T) :
    dist (∫ x in (0 : ℝ)..t, f x) (∫ x in (0 : ℝ)..t, g x) ≤ T*c := by
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  rw [dist_eq_norm, ← intervalIntegral.integral_sub
    ((hf.mono hs).intervalIntegrable_of_Icc ht.1)
    ((hg.mono hs).intervalIntegrable_of_Icc ht.1)]
  have hb (x : ℝ) (hx : x ∈ uIoc 0 t) : ‖f x - g x‖ ≤ c := by
    rw [uIoc_of_le ht.1] at hx
    rw [← dist_eq_norm]
    exact he x (hs (Ioc_subset_Icc_self hx))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
  rw [sub_zero, abs_of_nonneg ht.1, mul_comm]
  exact mul_le_mul_of_nonneg_right ht.2 hc

theorem primitive_uniform {F : ℕ → ℝ → E'} {f : ℝ → E'}
    (hT : 0 ≤ T) (hc : ∀ j, ContinuousOn (F j) (Icc 0 T))
    (hf : ContinuousOn f (Icc 0 T)) (h : TendstoUniformlyOn F f atTop (Icc 0 T)) :
    TendstoUniformlyOn (fun j t => ∫ s in (0 : ℝ)..t, F j s)
      (fun t => ∫ s in (0 : ℝ)..t, f s) atTop (Icc 0 T) := by
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  have he : 0 < ε / (T+1) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h _ he] with j hj
  intro t ht
  refine (primitive_bound hf (hc j) he.le (fun s hs => (hj s hs).le) ht).trans_lt ?_
  calc
    T * (ε / (T+1)) < (T+1) * (ε / (T+1)) := mul_lt_mul_of_pos_right (lt_add_one T) he
    _ = ε := mul_div_cancel₀ ε (by positivity)

end Strauss.High.Grid
end
