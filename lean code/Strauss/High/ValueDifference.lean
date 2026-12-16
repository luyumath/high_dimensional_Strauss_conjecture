module

public import Strauss.High.SliceCurves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identifying differences of iterates with the actual partial sums. -/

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

theorem CorrectionSequence.value_ae (ht : 0 ≤ t) (d : ℝ) (j : ℕ) :
    ⇑(sliceLp d (s.value j) t) =ᵐ[volume] fun x => s.value j (t,x) :=
  sliceLp_ae (s.valid j).upper.regular.continuousOn (s.valid j).upper.cone ht d

theorem CorrectionSequence.value_diff_ae (ht : 0 ≤ t) (d : ℝ) (N J : ℕ) :
    ⇑(sliceLp d (s.value N) t - sliceLp d (s.value J) t) =ᵐ[volume]
      fun x => s.value N (t,x) - s.value J (t,x) :=
  (Lp.coeFn_sub _ _).trans ((s.value_ae ht d N).sub (s.value_ae ht d J))

theorem CorrectionSequence.value_jump (ht : 0 ≤ t) (d : ℝ) (j : ℕ) :
    sliceLp d (s.value (j+1)) t - sliceLp d (s.value j) t =
      compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal d) := by
  apply Lp.ext
  refine ((s.value_diff_ae ht d (j+1) j).trans ?_).trans
    (compactLp_ae (test_slice (s.patch j) t) _).symm
  exact ae_of_all _ fun x => by simp only [s.add j, Pi.add_apply, add_sub_cancel_left]

theorem range_difference {E : Type*} [AddCommGroup E] (f g : ℕ → E)
    (h : ∀ j, f (j+1) - f j = g j) (N J : ℕ) :
    f N - f J = (∑ j ∈ Finset.range N, g j) - ∑ j ∈ Finset.range J, g j := by
  have hsum (m : ℕ) : ∑ j ∈ Finset.range m, g j = f m - f 0 := by
    simpa only [h] using Finset.sum_range_sub f m
  rw [hsum, hsum, sub_sub_sub_cancel_right]

theorem CorrectionSequence.value_difference (ht : 0 ≤ t) (d : ℝ) (N J : ℕ) :
    let u := fun j => compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal d)
    sliceLp d (s.value N) t - sliceLp d (s.value J) t =
      (∑ j ∈ Finset.range N, u j) - ∑ j ∈ Finset.range J, u j :=
  range_difference (fun j => sliceLp d (s.value j) t) _ (s.value_jump ht d) N J

theorem CorrectionSequence.compare_difference [NeZero n]
    (ht : 0 ≤ t) (htT : t ≤ T) (N J : ℕ) :
    ‖sliceLp (q p hp) (s.value N) t - sliceLp (q p hp) (s.value J) t‖ ≤
      volume.real (ball (0 : Space n) (T+r)) ^ (1 / q p hp - 1/p) *
        ‖sliceLp p (s.value N) t - sliceLp p (s.value J) t‖ := by
  refine norm_on_ball (zero_lt_one.trans (q_bounds hp).1)
    (lt_min_iff.mp (q_bounds hp).2).1.le ?_ (s.value_diff_ae ht p N J)
      (s.value_diff_ae ht _ N J)
  intro x hx
  have hxt := lt_of_le_of_lt (add_le_add_left htT r) hx
  rw [(s.valid N).upper.cone t ht x hxt, (s.valid J).upper.cone t ht x hxt, sub_zero]

end Strauss.High.Grid
end
