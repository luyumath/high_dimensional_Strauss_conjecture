module

import Strauss
import Mathlib.Tactic.NormNum

open Strauss Strauss.High

-- Test the public entry point, including every auxiliary declaration.
#check Strauss.High.one_lt_of_pConf_lt
#print axioms Strauss.High.one_lt_of_pConf_lt
#check Strauss.High.pConf_lt_iff_alpha_lt_m
#print axioms Strauss.High.pConf_lt_iff_alpha_lt_m
#check Strauss.High.q_sub_one
#print axioms Strauss.High.q_sub_one
#check Strauss.High.p_sub_q
#print axioms Strauss.High.p_sub_q
#check Strauss.High.p_div_q
#print axioms Strauss.High.p_div_q
#check Strauss.High.q_bounds
#print axioms Strauss.High.q_bounds
#check Strauss.High.five_le_m
#print axioms Strauss.High.five_le_m
#check Strauss.High.nu
#print axioms Strauss.High.nu
#check Strauss.High.nu_pos
#print axioms Strauss.High.nu_pos
#check Strauss.High.dim_add_one_lt_mul_p
#print axioms Strauss.High.dim_add_one_lt_mul_p
#check Strauss.High.dim_lt_mul_q_iff
#print axioms Strauss.High.dim_lt_mul_q_iff
#check Strauss.High.alpha_add_one_mul_q
#print axioms Strauss.High.alpha_add_one_mul_q
#check Strauss.High.alpha_mul_p
#print axioms Strauss.High.alpha_mul_p
#check Strauss.High.highIndices
#print axioms Strauss.High.highIndices

-- Unfold all exponents in the target. No hypothesis on p besides the strict threshold.
example (n : ℕ) (p : ℝ) (hn : 11 ≤ n) (hp : 1 + 4 / ((n : ℝ) - 1) < p) :
    let a := 2 / (p - 1)
    let r := 2 * p / (p + 1)
    let d := (n : ℝ)
    0 < a ∧ a < (d - 1) / 2 ∧ 5 ≤ (d - 1) / 2 ∧
    1 < r ∧ r < min p 2 ∧ 0 < d - 2 - a ∧
    d + 1 < (d - 2) * p ∧ d < (d - 1) * r ∧
    d - a * p = d - 2 - a ∧ d - (a + 1) * r = d - 2 - a :=
  highIndices n p hn hp

-- At n = 11 the endpoint gives alpha = m and is excluded.
example : ¬ pConf 11 (by decide) < 7 / 5 ∧
    alpha (7 / 5) (by norm_num) = m 11 := by
  norm_num [pConf, alpha, m]

example (p : ℝ) : pConf 11 (by decide) < p ↔ 7 / 5 < p := by
  norm_num [pConf]

-- Apply the general theorem in dimension eleven for every real p above 7/5.
example (p : ℝ) (hp : 7 / 5 < p) :
    (11 : ℝ) + 1 < (11 - 2) * p ∧ (11 : ℝ) < (11 - 1) * (2 * p / (p + 1)) :=
  have hc : pConf 11 (by decide) < p :=
    lt_of_eq_of_lt (by norm_num [pConf] : pConf 11 (by decide) = 7 / 5) hp
  let ⟨_, _, _, _, _, _, hnp, hnq, _, _⟩ := highIndices 11 p (by decide) hc
  ⟨hnp, hnq⟩

open Strauss.High.Grid MeasureTheory Set
open scoped ContDiff

#check Strauss.High.weakMany
#print axioms Strauss.High.weakMany
#check Strauss.High.weightedMany
#print axioms Strauss.High.weightedMany

#check Strauss.Checks.boundOnSlice
#print axioms Strauss.Checks.boundOnSlice

-- Exercise both interfaces in dimension eleven without a fixed exponent.
section
variable {p a b R : ℝ} (hp : 7 / 5 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
variable (hR : 0 < R) (f g : SpatialTest 11) (hs : DataInBall f g R)
#check weakMany (n := 11) (by decide)
  (lt_of_eq_of_lt (by norm_num [pConf] : pConf 11 (by decide) = 7 / 5) hp) hR f g hs
#check weightedMany (n := 11) (by decide)
  (lt_of_eq_of_lt (by norm_num [pConf] : pConf 11 (by decide) = 7 / 5) hp) ha hb hR f g hs
end
