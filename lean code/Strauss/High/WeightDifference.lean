module

public import Strauss.High.LogWeight
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differences of W for nonnegative times. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p r R t s ε α : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem sub_le_log_sub {u v : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) :
    |u - v| ≤ |Real.log u - Real.log v| := by
  have hd : ∀ s ∈ Iic (0:ℝ), ‖deriv Real.exp s‖ ≤ 1 := by
    intro s hs
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos s)]
    exact Real.exp_le_one_iff.mpr hs
  have h := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun s _ => Real.differentiableAt_exp) hd (Real.log_nonpos hv.1.le hv.2)
      (Real.log_nonpos hu.1.le hu.2)
  simpa only [Real.exp_log hu.1, Real.exp_log hv.1, Real.norm_eq_abs, one_mul] using h

theorem weight_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y : Space n) :
    |weight a b (t,x) - weight a b (s,y)| ≤ b * dist t s + a/2 * dist x y :=
  (sub_le_log_sub ((isWeight_weight n ha hb).2 (t,x) ht)
    ((isWeight_weight n ha hb).2 (s,y) hs)).trans (log_weight_diff ha hb ht hs x y)

end Strauss.High.Grid
end
