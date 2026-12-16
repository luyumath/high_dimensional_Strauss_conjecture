module

public import Strauss.High.VectorClass
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise bounds on the fixed ball of radius T + r imply the initial Lp and Lq comparisons. -/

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

theorem class_bound {f : Space n → ℝ}
    {z : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (hd : 0 < d) (hA : 0 ≤ A) (hz : ⇑z =ᵐ[volume] f)
    (hs : ∀ x, T+r < ‖x‖ → f x = 0) (hb : ∀ x, ‖f x‖ ≤ A) :
    ‖z‖ ≤ A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/d) := by
  let K := closedBall (0 : Space n) (T+r)
  have hm : MeasurableSet K := measurableSet_closedBall
  have hf : volume K ≠ ⊤ := measure_closedBall_lt_top.ne
  let v := indicatorConstLp (ENNReal.ofReal d) hm hf A
  have h : ‖z‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have hv : ⇑v =ᵐ[volume] K.indicator (fun _ => A) := indicatorConstLp_coeFn
    filter_upwards [hz,hv] with x hx hvx
    rw [hx,hvx]
    by_cases h : x ∈ K
    · rw [indicator_of_mem h, Real.norm_of_nonneg hA]
      exact hb x
    · have hx' : T+r < ‖x‖ := lt_of_not_ge fun h' =>
        h (mem_closedBall.mpr ((dist_zero_right x).trans_le h'))
      rw [indicator_of_notMem h, hs x hx']
  unfold v at h
  rw [norm_indicatorConstLp (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hd.le, Real.norm_eq_abs, abs_of_nonneg hA] at h
  exact h

theorem comparison_on_ball [Fact (1 ≤ ENNReal.ofReal d)] (hd : 0 < d)
    (hw : ContinuousOn w (forwardDomain n)) (hV : ContinuousOn V (forwardDomain n))
    (hs : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → w (y,x) = 0)
    (hS : ∀ y ≥ 0, ∀ x, y+r < ‖x‖ → V (y,x) = 0)
    (ht : 0 ≤ t) (htT : t ≤ T) (hA : 0 ≤ A)
    (hb : ∀ x, ‖w (t,x) - ε * V (t,x)‖ ≤ A) :
    ‖sliceLp d w t - ε • sliceLp d V t‖ ≤
      A * volume.real (closedBall (0 : Space n) (T+r)) ^ (1/d) := by
  have he : ⇑(sliceLp d w t - ε • sliceLp d V t) =ᵐ[volume]
      fun x => w (t,x) - ε * V (t,x) :=
    (Lp.coeFn_sub _ _).trans ((sliceLp_ae hw hs ht d).sub
      ((Lp.coeFn_smul _ _).trans ((sliceLp_ae hV hS ht d).const_smul ε)))
  refine class_bound hd hA he ?_ hb
  intro x hx
  have hxt := lt_of_le_of_lt (add_le_add_left htT r) hx
  rw [hs _ ht x hxt,hS _ ht x hxt,mul_zero,sub_zero]

end Strauss.High.Grid
end
