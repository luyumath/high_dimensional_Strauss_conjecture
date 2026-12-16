module

public import Strauss.High.IncrementTails
public import PDE.Analysis.MeasureTheory.Lp.CompareExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Hölder comparison for two spatial classes of the same function. -/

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

theorem norm_on_support {f : Space n → ℝ} {K : Set (Space n)}
    {u : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    {v : Lp ℝ (ENNReal.ofReal e) (volume : Measure (Space n))}
    (he : 0 < e) (hed : e ≤ d) (hK : volume K ≠ ⊤) (hf : Function.support f ⊆ K)
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] f) :
    ‖v‖ ≤ volume.real K ^ (1/e - 1/d) * ‖u‖ := by
  have hm := (Lp.aestronglyMeasurable u).congr hu
  have ha := eLpNorm_le_eLpNorm_mul_rpow_measure_of_support_subset
    (ENNReal.ofReal_le_ofReal hed) hm hf
  rw [ENNReal.toReal_ofReal he.le, ENNReal.toReal_ofReal (he.le.trans hed),
    ← eLpNorm_congr_ae (p := ENNReal.ofReal e) hv,
    ← eLpNorm_congr_ae (p := ENNReal.ofReal d) hu] at ha
  have hs := sub_nonneg.mpr (one_div_le_one_div_of_le he hed)
  have ht := ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u) (ENNReal.rpow_ne_top_of_nonneg hs hK)
  rw [Lp.norm_def, Lp.norm_def, Measure.real, ENNReal.toReal_rpow, mul_comm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono ht ha

theorem norm_on_ball [NeZero n] {f : Space n → ℝ}
    {u : Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    {v : Lp ℝ (ENNReal.ofReal e) (volume : Measure (Space n))}
    (he : 0 < e) (hed : e ≤ d) (hf : ∀ x, r < ‖x‖ → f x = 0)
    (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] f) :
    ‖v‖ ≤ volume.real (ball (0 : Space n) r) ^ (1/e - 1/d) * ‖u‖ := by
  have hK : Function.support f ⊆ closedBall (0 : Space n) r := fun x hx =>
    mem_closedBall.mpr ((dist_zero_right x).trans_le (le_of_not_gt fun h => hx (hf x h)))
  have h := norm_on_support he hed measure_closedBall_lt_top.ne hK hu hv
  simpa only [Measure.real, Measure.addHaar_closedBall_eq_addHaar_ball] using h

end Strauss.High.Grid
end
