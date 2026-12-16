module

public import Strauss.High.PatchJet
public import Strauss.High.ScaledIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common change of variables for h and the norm of its full derivative. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {A l k s ν : ℝ}

def profileMoment (n : ℕ) (A k s : ℝ) : ℝ :=
  A^s * ∫ y : Space n, profile (k*s) ‖y‖

theorem profileMoment_nonneg (n : ℕ) (hA : 0 < A) (k s : ℝ) :
    0 ≤ profileMoment n A k s := by
  refine mul_nonneg (Real.rpow_nonneg hA.le _) (integral_nonneg fun y => ?_)
  unfold profile
  positivity

theorem power_integral (hn : 0 < n) (hA : 0 < A) (hl : 0 < l) (hs : 0 < s)
    (hk : (n : ℝ) < k*s) (he : (n : ℝ) - (k-ν)*s = ν)
    (z : Space n) (f : Space n → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hu : ∀ x, f x ≤ A*l^ν*regRadius l (x-z)^(-k)) :
    (∫ x, f x ^ s) ≤ profileMoment n A k s * l^ν := by
  let g := fun x : Space n => (l^2 + ‖x‖^2)^(-(k*s)/2)
  have hg : Integrable g := (scale_integral hn hk hl).1
  have hval : (∫ x, g x) = l^((n : ℝ)-k*s) * (∫ y : Space n, profile (k*s) ‖y‖) :=
    (scale_integral hn hk hl).2.1
  have hd (x : Space n) : f x ^ s ≤ (A*l^ν)^s * g (x-z) := by
    have hr := regRadius_pos hl (x-z)
    refine (Real.rpow_le_rpow (hf x) (hu x) hs.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ A*l^ν) (by positivity),
      ← Real.rpow_mul hr.le, neg_mul, regRadius_power]
  calc
    _ ≤ ∫ x, (A*l^ν)^s * g (x-z) :=
      integral_mono_of_nonneg (Eventually.of_forall fun x => Real.rpow_nonneg (hf x) _)
        ((hg.comp_sub_right z).const_mul _) (Eventually.of_forall hd)
    _ = (A*l^ν)^s * (l^((n : ℝ)-k*s) * ∫ y : Space n, profile (k*s) ‖y‖) := by
      rw [integral_const_mul, integral_sub_right_eq_self g z, hval]
    _ = _ := by
      rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul hl.le,
        mul_assoc, ← mul_assoc (l^(ν*s)), ← Real.rpow_add hl,
        show ν*s+((n : ℝ)-k*s) = ν by linarith, profileMoment]
      ring

end Strauss.High.Grid
end
