module

public import Strauss.High.ForwardWave
public import Strauss.High.Indices
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The transition in Section 3.1, with the two unscaled arguments of the flat exponential. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

def smoothCut (a b y : ℝ) : ℝ :=
  expNegInvGlue (y-a) / (expNegInvGlue (y-a) + expNegInvGlue (b-y))

theorem smoothCut_denom (hab : a < b) (y : ℝ) :
    0 < expNegInvGlue (y-a) + expNegInvGlue (b-y) :=
  (lt_or_ge a y).elim
    (fun hy => add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.mpr hy))
      (expNegInvGlue.nonneg _))
    (fun hy => add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
      (expNegInvGlue.pos_of_pos (sub_pos.mpr (hy.trans_lt hab))))

theorem smoothCut_smooth (hab : a < b) : ContDiff ℝ ∞ (smoothCut a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div
    ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).add
      (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))
    (fun y => (smoothCut_denom hab y).ne')

theorem smoothCut_nonneg (a b y : ℝ) : 0 ≤ smoothCut a b y :=
  div_nonneg (expNegInvGlue.nonneg _)
    (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem smoothCut_le_one (hab : a < b) (y : ℝ) : smoothCut a b y ≤ 1 :=
  (div_le_one (smoothCut_denom hab y)).mpr (le_add_of_nonneg_right (expNegInvGlue.nonneg _))

theorem smoothCut_zero (b : ℝ) (hy : y ≤ a) : smoothCut a b y = 0 := by
  simp only [smoothCut,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hy),zero_div]

theorem smoothCut_one (hab : a < b) (hy : b ≤ y) : smoothCut a b y = 1 := by
  simpa only [smoothCut,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hy),add_zero] using
    div_self (expNegInvGlue.pos_of_pos (sub_pos.mpr (hab.trans_le hy))).ne'

theorem smoothCut_mono (hab : a < b) : Monotone (smoothCut a b) :=
  fun u v huv =>
    have hm := mul_le_mul (expNegInvGlue.monotone (sub_le_sub huv (le_refl a)))
      (expNegInvGlue.monotone (sub_le_sub (le_refl b) huv))
      (expNegInvGlue.nonneg (b-v)) (expNegInvGlue.nonneg (v-a))
    (div_le_div_iff₀ (smoothCut_denom hab u) (smoothCut_denom hab v)).mpr
      (by simpa only [mul_add,mul_comm (expNegInvGlue (u-a)) (expNegInvGlue (v-a)),
        add_le_add_iff_left] using hm)

theorem smoothCut_slope (hab : a < b) (y : ℝ) : 0 ≤ deriv (smoothCut a b) y :=
  (smoothCut_mono hab).deriv_nonneg

theorem smoothCut_slope_zero (hab : a < b) (hy : y ≤ a ∨ b ≤ y) :
    deriv (smoothCut a b) y = 0 :=
  hy.elim (fun h => IsLocalMin.deriv_eq_zero
    (show IsLocalMin (smoothCut a b) y from Eventually.of_forall fun v =>
      (smoothCut_zero b h).trans_le (smoothCut_nonneg a b v)))
    (fun h => IsLocalMax.deriv_eq_zero
      (show IsLocalMax (smoothCut a b) y from Eventually.of_forall fun v =>
        (smoothCut_le_one hab v).trans_eq (smoothCut_one hab h).symm))

theorem smoothCut_slope_bound (hab : a < b) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, deriv (smoothCut a b) y ≤ D :=
  have hc : HasCompactSupport (deriv (smoothCut a b)) :=
    HasCompactSupport.intro (K := Icc a b) isCompact_Icc fun _ hy =>
      smoothCut_slope_zero hab (or_iff_not_imp_left.mpr fun h =>
        le_of_not_ge fun hv => hy ⟨(lt_of_not_ge h).le,hv⟩)
  let ⟨D,hD⟩ := abs_bound_of_compact
    (contDiff_infty_iff_deriv.mp (smoothCut_smooth hab)).2.continuous hc
  ⟨D,(abs_nonneg _).trans (hD 0),fun y => (le_abs_self _).trans (hD y)⟩

end Strauss.High.Grid
end
