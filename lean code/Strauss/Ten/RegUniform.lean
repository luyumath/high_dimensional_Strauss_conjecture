module

public import Strauss.Ten.RegBounds

/-! Lemma 5.A5(4). Uniform derivative bounds and the exceptional highest-order coefficient. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {δ y p μ : ℝ} {l k : ℕ}

def regBound (p : ℝ) : ℝ := regConst p * (2:ℝ)^p

theorem regBound_pos (p : ℝ) : 0 < regBound p :=
  mul_pos (regConst_pos _) (by positivity)

theorem regPower_lower (hδ : 0 < δ) (hd : δ < 1) (hp : 0 ≤ p)
    (hl : 1 ≤ l) (hu : l ≤ 3) (hlp : (l:ℝ) ≤ p) (hy : |y| ≤ 1) :
    |iteratedDeriv l (regPower p δ) y| ≤ regBound p := by
  have hb : |y| + δ ≤ 2 := by linarith
  have he : 0 ≤ p-l := sub_nonneg.mpr hlp
  exact (regPower_bound hδ hp hl hu y).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (by positivity) hb he).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self _ (Nat.cast_nonneg _))))
    (regConst_pos _).le)

theorem regPower_strict_lower (hδ : 0 < δ) (hd : δ < 1) (hp : 1 < p)
    (hkp : (k:ℝ) < p+1/2) (hk : k ≤ 3) (hl : 1 ≤ l) (hlk : l < k) (hy : |y| ≤ 1) :
    |iteratedDeriv l (regPower p δ) y| ≤ regBound p := by
  have hl' : (l:ℝ) + 1 ≤ k := by exact_mod_cast hlk
  exact regPower_lower hδ hd (zero_le_one.trans hp.le) hl (hlk.le.trans hk) (by linarith) hy

theorem regPower_top_sq (hδ : 0 < δ) (hd : δ < 1) (hμ : 0 < μ) (hp : μ < p)
    (hk : 1 ≤ k) (hk' : k ≤ 3) (hy : |y| ≤ 1) :
    |iteratedDeriv k (regPower p δ) y|^2 ≤ regBound p ^ 2 / (|y|+δ)^(2*((k:ℝ)-μ)) := by
  let D := |y|+δ
  have hD : 0 < D := by unfold D; positivity
  have hd₂ : D ≤ 2 := by unfold D; linarith
  have hq : D^(2*(p-μ)) ≤ (2:ℝ)^(2*p) :=
    (Real.rpow_le_rpow hD.le hd₂ (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  refine (pow_le_pow_left₀ (abs_nonneg _) (regPower_bound hδ (hμ.trans hp).le hk hk' y) 2).trans ?_
  change (regConst p * D^(p-k))^2 ≤ (regConst p * (2:ℝ)^p)^2 / D^(2*((k:ℝ)-μ))
  rw [mul_pow, sq_rpow_eq hD.le, show 2*(p-k) = 2*(p-μ)-2*((k:ℝ)-μ) by ring,
    Real.rpow_sub hD, mul_pow, sq_rpow_eq (by norm_num : (0:ℝ) ≤ 2), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (by positivity)) (sq_nonneg _)

theorem regPower_value (hδ : 0 < δ) (hd : δ < 1) (hp : 1 < p) (hy : |y| ≤ 1) :
    |regPower p δ y| ≤ regBound p * |y| := by
  have hm : ∀ x ∈ Icc (-1:ℝ) 1, ‖deriv (regPower p δ) x‖ ≤ regBound p := by
    intro x hx
    rw [Real.norm_eq_abs, ← iteratedDeriv_one]
    exact regPower_lower hδ hd (zero_le_one.trans hp.le) le_rfl (by decide)
      (by simpa using hp.le) (abs_le.mpr hx)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ ↦ ((contDiff_regPower hδ p).differentiable (by simp)) x) hm (convex_Icc _ _)
    (show (0:ℝ) ∈ Icc (-1:ℝ) 1 by norm_num) (abs_le.mp hy)
  rw [regPower_zero hδ, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

end Strauss.Ten
