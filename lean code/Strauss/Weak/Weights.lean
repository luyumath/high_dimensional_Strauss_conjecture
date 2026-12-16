module

public import Strauss.Weak.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The two coefficients of (1.3) and (6.1), on the same time domain. -/

@[expose] public section
noncomputable section

open Set

namespace Strauss
namespace Weak

variable {n : ℕ} {a b : ℝ}

/-- The bracket in Section 1.5. -/
def bracket (x : Space n) : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)

/-- In (6.1) the exponent a is spatial, b temporal. -/
def weight (a b : ℝ) (z : ℝ × Space n) : ℝ :=
  1 / (bracket z.2 ^ a * (1 + z.1) ^ b)

theorem one_le_bracket (x : Space n) : 1 ≤ bracket x :=
  Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖x‖)))

theorem weight_denom_ge_one (ha : 0 ≤ a) (hb : 0 ≤ b) (z : ℝ × Space n) (ht : z.1 ∈ time) :
    1 ≤ bracket z.2 ^ a * (1 + z.1) ^ b :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (one_le_bracket _) ha)
    (Real.one_le_rpow (le_add_of_nonneg_right ht) hb)

theorem isWeight_weight (n : ℕ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsWeight (weight (n := n) a b) :=
  have hc : Continuous (fun z : ℝ × Space n => bracket z.2) :=
    (continuous_const.add (continuous_snd.norm.pow 2)).sqrt
  have hd : Continuous (fun z : ℝ × Space n => bracket z.2 ^ a * (1 + z.1) ^ b) :=
    (hc.rpow_const fun _ => Or.inr ha).mul
      ((continuous_const.add continuous_fst).rpow_const fun _ => Or.inr hb)
  ⟨continuousOn_const.div hd.continuousOn fun z hz =>
      (zero_lt_one.trans_le (weight_denom_ge_one ha hb z hz.1)).ne',
    fun z hz =>
      have h := weight_denom_ge_one ha hb z hz
      ⟨one_div_pos.mpr (zero_lt_one.trans_le h),
        (one_div_le_one_div_of_le zero_lt_one h).trans_eq (div_one 1)⟩⟩

theorem weight_zero_zero (n : ℕ) :
    weight (n := n) 0 0 = fun _ => 1 := by
  funext z
  simp only [weight, Real.rpow_zero, mul_one, div_one]

theorem isWeight_one (n : ℕ) : IsWeight (fun _ : ℝ × Space n => 1) :=
  weight_zero_zero n ▸ isWeight_weight n le_rfl le_rfl

end Weak

end Strauss
end
