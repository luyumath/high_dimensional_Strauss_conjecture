module

public import Strauss.Ten.StepMass

/-! Lemma 5.A5(1,2). Exact integrals for the fourth-order term at zero and for the linear term at infinity. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s p μ a A R : ℝ} {m : ℕ} {w : ℝ → ℝ} {x : ℝ}

theorem stepMass_fourth (hR : 0 < R) (hs : s < 4) (hA : 0 ≤ A) (p : ℝ) :
    stepMass s (Ioo 0 R) (fun h ↦ A^p * (h/R)^4) =
      ENNReal.ofReal (A^(2*p) * R^(-(2*s)) / (8-2*s)) := by
  have he : ∀ h ∈ Ioo 0 R, (A^p * (h/R)^4)^2 = A^(2*p) / R^8 * h^((8:ℕ):ℝ) := by
    intro h _
    rw [mul_pow, sq_rpow_eq hA, ← pow_mul, div_pow, Real.rpow_natCast]
    ring
  have h8 : 2*s < ((8:ℕ):ℝ) := by norm_num; linarith
  rw [stepMass_low hR (by positivity : 0 ≤ A^(2*p)/R^8) h8 he,
    sub_eq_add_neg _ (2*s), Real.rpow_add hR, Real.rpow_natCast, Nat.cast_ofNat,
    div_mul_eq_mul_div, mul_left_comm (A^(2*p)), mul_div_cancel_left₀ _ (pow_ne_zero 8 hR.ne')]
  rw [sub_eq_add_neg]

theorem stepMass_linear (hR : 0 < R) (hμ : μ < s) (ha : 0 ≤ a) :
    stepMass s (Ioi R) (fun h ↦ (a*h)^μ) =
      ENNReal.ofReal ((a*R)^(2*μ) * R^(-(2*s)) / (2*(s-μ))) := by
  have he : ∀ h ∈ Ioi R, ((a*h)^μ)^2 = a^(2*μ) * h^(2*μ) := by
    intro h hh
    have hh₀ := (hR.trans hh).le
    rw [sq_rpow_eq (mul_nonneg ha hh₀), Real.mul_rpow ha hh₀]
  rw [stepMass_high hR (Real.rpow_nonneg ha (2*μ)) (by linarith : 2*μ < 2*s) he,
    sub_eq_add_neg (2*μ), Real.rpow_add hR, Real.mul_rpow ha hR.le, ← mul_assoc,
    mul_sub]

theorem jet_first_le (hm : 1 ≤ m) (hR : 0 < R) (hb : jetBound m |w x| (jetSize w x) R) :
    jetSize w x 1 * R ≤ |w x| := by
  have h := hb 1 (Finset.mem_Icc.mpr ⟨le_rfl,hm⟩)
  rw [pow_one] at h
  exact (mul_le_mul_of_nonneg_left (by linarith : R ≤ 16*R) (jetSize_nonneg _ _ _)).trans h

theorem stepMass_linear_le (hR : 0 < R) (hμ : μ < s) (hμ₀ : 0 ≤ μ) (ha : 0 ≤ a)
    (haR : a*R ≤ A) :
    stepMass s (Ioi R) (fun h ↦ capPower μ (a*h^1)) ≤
      ENNReal.ofReal (A^(2*μ) * R^(-(2*s)) / (2*(s-μ))) := by
  refine (stepMass_mono s measurableSet_Ioi (Ioi_subset_Ioi hR.le)
    (g := fun h ↦ (a*h)^μ) ?_).trans ?_
  · intro h hh
    rw [pow_one, abs_of_nonneg (capPower_nonneg μ (mul_nonneg ha (hR.trans hh).le))]
    exact min_le_right _ _
  · rw [stepMass_linear hR hμ ha]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (mul_nonneg ha hR.le) haR (by positivity))
        (Real.rpow_nonneg hR.le _)) (by linarith))

end Strauss.Ten
