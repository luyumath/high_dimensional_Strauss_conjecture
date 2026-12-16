module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summing low and high frequency majorants, with j = 0 included in the low frequencies. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

def dyadicFactor (s d : ℝ) (j : ℤ) : ℝ :=
  if j ≤ 0 then ((2:ℝ)^j)^s else ((2:ℝ)^j)^d

theorem dyadic_pow (s : ℝ) (j : ℤ) : ((2:ℝ)^j)^s = ((2:ℝ)^s)^j := by
  rw [← Real.rpow_intCast_mul (by norm_num), mul_comm, Real.rpow_mul_intCast (by norm_num)]

theorem dyadic_sum (hs : 0 < s) (hd : d < 0) :
    HasSum (dyadicFactor s d) (1/(1-2^(-s)) + 2^d/(1-2^d)) := by
  have h₁ := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (neg_lt_zero.mpr hs)
  have h₂ := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) hd
  refine (Equiv.neg ℤ).hasSum_iff.mp ?_
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · rw [one_div]
    refine (hasSum_geometric_of_lt_one (by positivity) h₁).congr_fun ?_
    intro i
    change dyadicFactor s d (-(i:ℤ)) = (2^(-s))^i
    rw [dyadicFactor, ite_eq_left (by omega), dyadic_pow, zpow_neg, zpow_natCast,
      Real.rpow_neg (by norm_num), inv_pow]
  · rw [div_eq_mul_inv]
    refine ((hasSum_geometric_of_lt_one (by positivity) h₂).mul_left (2^d)).congr_fun ?_
    intro i
    change dyadicFactor s d (-(-((i:ℤ)+1))) = 2^d*(2^d)^i
    rw [neg_neg, dyadicFactor, ite_eq_right (by omega), dyadic_pow, ← Nat.cast_add_one, zpow_natCast,
      pow_succ']

theorem dyadic_norm_bound {E : Type*} [SeminormedAddCommGroup E] {u : ℤ → E} {w : E}
    (hs : 0 < s) (hd : d < 0) (h : HasSum u w)
    (hb : ∀ j, ‖u j‖ ≤ A * dyadicFactor s d j) :
    ‖w‖ ≤ A*(1/(1-2^(-s)) + 2^d/(1-2^d)) :=
  h.norm_le_of_bounded ((dyadic_sum hs hd).mul_left A) hb

end Strauss.High.Grid
end
