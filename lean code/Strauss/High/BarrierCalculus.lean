module

public import Strauss.High.BarrierProfile
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Second derivatives of the products and compositions in the barrier. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {f g : ℝ → ℝ} {t d y : ℝ}

theorem deriv_two_mul (hf : ContDiffAt ℝ 2 f t) (hg : ContDiffAt ℝ 2 g t) :
    deriv (deriv (fun u => f u * g u)) t =
      deriv (deriv f) t * g t + 2 * deriv f t * deriv g t + f t * deriv (deriv g) t := by
  have h := iteratedDeriv_fun_mul (n := 2) (f := f) (g := g) (x := t)
    (by simpa using hf) (by simpa using hg)
  norm_num [Finset.sum_range_succ, Nat.choose, iteratedDeriv_eq_iterate,
    Function.iterate_succ_apply] at h
  rw [h]
  ring

theorem deriv_two_sub_const (f : ℝ → ℝ) (d t : ℝ) :
    deriv (deriv (fun u => f (u-d))) t = deriv (deriv f) (t-d) := by
  rw [show deriv (fun u => f (u-d)) = (fun u => deriv f (u-d)) from
    funext (deriv_comp_sub_const f d), deriv_comp_sub_const]

theorem deriv_two_const_sub (f : ℝ → ℝ) (d t : ℝ) :
    deriv (deriv (fun u => f (d-u))) t = deriv (deriv f) (d-t) := by
  rw [show deriv (fun u => f (d-u)) = -(fun u => deriv f (d-u)) from
    funext (deriv_comp_const_sub f d), deriv.neg, deriv_comp_const_sub, neg_neg]

theorem deriv_two_add_const (f : ℝ → ℝ) (d t : ℝ) :
    deriv (deriv (fun u => f (u+d))) t = deriv (deriv f) (t+d) := by
  rw [show deriv (fun u => f (u+d)) = (fun u => deriv f (u+d)) from
    funext (deriv_comp_add_const f d), deriv_comp_add_const]

theorem deriv_two_rpow (e : ℝ) (hd : 0 < d) :
    deriv (deriv (fun u : ℝ => u^e)) d = e*(e-1)*(d^e/d/d) := by
  have h : deriv (deriv (fun u : ℝ => u^e)) d = e*(e-1)*d^(e-2) := by
    simpa [Function.iterate_succ_apply, descPochhammer_succ_right] using
      Real.iter_deriv_rpow_const e d 2
  rw [h, show e-2=e-1-1 by ring, Real.rpow_sub_one hd.ne', Real.rpow_sub_one hd.ne']

theorem deriv_two_square (hf : ContDiffAt ℝ 2 f (t^2)) :
    deriv (deriv (fun u : ℝ => f (u^2))) t =
      (2*t)^2 * deriv (deriv f) (t^2) + 2 * deriv f (t^2) := by
  have h := iteratedDeriv_scomp_two (f := fun u : ℝ => u^2) (g := f) (x := t) hf
    (contDiffAt_id.pow 2)
  rw [iteratedDeriv_pow] at h
  norm_num [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, smul_eq_mul,
    Nat.descFactorial, deriv_pow_field, Function.comp_def] at h
  exact h

end Strauss.High.Grid
end
