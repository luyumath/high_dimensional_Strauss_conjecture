module

public import Strauss.High.WeightAmplitude
public import Strauss.High.CompactSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The lower bound for the weight on the finite propagation region. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
variable {n : ℕ} {a b p t s L R T σ τ w A B : ℝ}
variable {x y : Space n} {z z' : ℝ × Space n} {i : Index n}


def minimumWeight (a b R T : ℝ) : ℝ :=
  1 / (Real.sqrt (1+(T+R)^2) ^ a * (1+T)^b)

theorem minimumWeight_mem (ha : 0 ≤ a) (hb : 0 ≤ b) (hT : 0 ≤ T) :
    minimumWeight a b R T ∈ Ioc (0:ℝ) 1 := by
  have hx : 1 ≤ Real.sqrt (1+(T+R)^2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  have hd := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx ha)
    (Real.one_le_rpow (le_add_of_nonneg_right hT) hb)
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le hd),
    (one_div_le_one_div_of_le zero_lt_one hd).trans_eq (div_one 1)⟩

theorem minimumWeight_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 ≤ t) (htT : t ≤ T) (hx : ‖x‖ ≤ t+R) :
    minimumWeight a b R T ≤ weight a b (t,x) := by
  have hxr := hx.trans (add_le_add_left htT R)
  have hbr : bracket x ≤ Real.sqrt (1+(T+R)^2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hxr 2) 1)
  have hpos := zero_lt_one.trans_le (one_le_bracket x)
  have hw := zero_lt_one.trans_le (weight_denom_ge_one (n := n) ha hb (t,x) ht)
  exact one_div_le_one_div_of_le hw (mul_le_mul
    (Real.rpow_le_rpow hpos.le hbr ha)
    (Real.rpow_le_rpow (by positivity : 0 ≤ 1+t) (add_le_add_right htT 1) hb)
    (by dsimp; positivity) (by positivity))

theorem fractional_weight (hp : 1 < p) (hw : w ∈ Ioc (0:ℝ) 1) :
    w ≤ w^(1/(p+1)) ∧ w^(1/(p+1)) ≤ 1 := by
  have hd : 0 < p+1 := by linarith
  have hle : 1/(p+1) ≤ (1:ℝ) := by rw [div_le_iff₀ hd]; linarith
  exact ⟨(Real.rpow_one w).symm.trans_le (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2 hle),
    (Real.rpow_le_rpow_of_exponent_ge hw.1 hw.2
      (by positivity : 0 ≤ 1/(p+1))).trans_eq (Real.rpow_zero w)⟩

end Strauss.High.Grid
end
