module

public import Strauss.High.LogBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Oscillation of the logarithm on an enlarged cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}


theorem log_weight (a b : ℝ) (ht : 0 ≤ t) (x : Space n) :
    Real.log (weight a b (t,x)) = -(a * Real.log (bracket x) + b * Real.log (1+t)) := by
  have hx := zero_lt_one.trans_le (one_le_bracket x)
  have hs : 0 < 1+t := by positivity
  change Real.log (1 / (bracket x ^ a * (1+t)^b)) = _
  rw [Real.log_div one_ne_zero (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_one,
    Real.log_rpow hx, Real.log_rpow hs, zero_sub]

theorem log_weight_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (x y : Space n) :
    |Real.log (weight a b (t,x)) - Real.log (weight a b (s,y))| ≤
      b*dist t s + a/2*dist x y := by
  rw [log_weight a b ht, log_weight a b hs,
    show -(a*Real.log (bracket x)+b*Real.log (1+t)) -
      -(a*Real.log (bracket y)+b*Real.log (1+s)) =
      -(b*(Real.log (1+t)-Real.log (1+s)) +
        a*(Real.log (bracket x)-Real.log (bracket y))) by ring, abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (log_time_diff ht hs) hb)
    ((mul_le_mul_of_nonneg_left (log_bracket_diff x y) ha).trans_eq (by ring))

theorem log_weight_cylinder (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (ht : 0 ≤ z.1) (hs : 0 ≤ z'.1) (hz : z ∈ cylinder L R i)
    (hz' : z' ∈ cylinder L R i) :
    |Real.log (weight a b z) - Real.log (weight a b z')| ≤
      3*b*L + a*Real.sqrt n*R := by
  have hd : dist z.1 z'.1 ≤ 3*L := by
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨by linarith only [hz.1.2, hz'.1.1],
      by linarith only [hz'.1.2, hz.1.1]⟩
  apply (log_weight_diff ha hb ht hs z.2 z'.2).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left hd hb)
    (mul_le_mul_of_nonneg_left (cube_dist hR hz.2 hz'.2) (by positivity : 0 ≤ a/2))).trans_eq
      (by ring)

end Strauss.High.Grid
end
