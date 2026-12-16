module

public import Strauss.High.CutWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complete pointwise cutoff identity, with a separate proof on the axis. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

theorem barePhi_time_D (a : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (x : Space n) :
    deriv (fun u => barePhi a R (u,x)) t =
      3*t^2*barrierF a R (t,x) +
      t^3 * (-(a+3)*(1+t+R)/barrierQ R (t,x)*barrierF a R (t,x)) := by
  have hu : ContDiffAt ℝ 2 (fun u => barrierF a R (u,x)) t :=
    ((barrierF_smooth (z := (t,x)) a hR ht).of_le (by simp)).comp
      (f := fun y => (y,x)) t (contDiffAt_id.prodMk contDiffAt_const)
  simp only [barePhi]
  rw [deriv_fun_mul (hasDerivAt_pow 3 t).differentiableAt
    (hu.differentiableAt (by norm_num)), deriv_pow_field, barrierF_time_D a hR ht x]
  norm_num

theorem barrierPhi_wave_inner (a : ℝ) (hbR : b < R) (hz : z ∈ forwardDomain n)
    (hx : ‖z.2‖ < z.1+b) :
    forwardWave (barrierPhi a R b) z = forwardWave (barePhi a R) z := by
  apply forwardWave_germ_eq hz
  filter_upwards [coneCut_one_near hbR hx] with y hy
  change coneCut R b y * barePhi a R y = barePhi a R y
  rw [hy, one_mul]

theorem barrierPhi_wave_eq (a : ℝ) (hb : 0 < b) (hbR : b < R) (ht : 0 ≤ t)
    (x : Space n) :
    forwardWave (barrierPhi a R b) (t,x) =
      coneCut R b (t,x)*forwardWave (barePhi a R) (t,x) +
      2*(t^2*barrierF a R (t,x)) *
        (deriv (smoothCut (-R) (-b)) (t-‖x‖) * cutBracket a (m n) t (1+t+R) ‖x‖) := by
  rcases eq_or_ne x 0 with h|h
  · subst x
    have hi : ‖(0 : Space n)‖ < t+b := norm_zero.trans_lt (add_pos_of_nonneg_of_pos ht hb)
    have hd := smoothCut_slope_zero (a := -R) (b := -b) (y := t-‖(0 : Space n)‖)
      (neg_lt_neg hbR) (Or.inr (by linarith))
    rw [barrierPhi_wave_inner (z := (t,0)) a hbR ht hi,
      coneCut_one (z := (t,0)) hbR hi.le, hd, zero_mul, mul_zero, one_mul, add_zero]
  · rw [barrierPhi_wave_product a hb hbR ht h, barePhi_time_D a (hb.trans hbR) ht x,
      bareRadial_deriv a (hb.trans hbR) ht x]
    simp only [barePhi,cutBracket,barrierQ]
    ring

end Strauss.High.Grid
end
