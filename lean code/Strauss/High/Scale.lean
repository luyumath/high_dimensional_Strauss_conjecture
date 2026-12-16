module

public import Strauss.High.Indices
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3.3. The scale is determined after the cutoff constants. -/

@[expose] public section
noncomputable section


namespace Strauss.High.Grid

variable {n : ℕ} {p τ κ ξ R C₁ : ℝ} {hp : 1 < p}

/-- Choose τ before the cylinder, so the spatial cutoff error is at most ξ/6. -/
theorem choose_tau (C₁ : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ C₁*τ ≤ 1/6 := by
  have hd : 0 < |C₁|+1 := by positivity
  refine ⟨min 1 (1/6/(|C₁|+1)), lt_min zero_lt_one (by positivity), min_le_left _ _, ?_⟩
  have ht : 0 ≤ min 1 (1/6/(|C₁|+1)) := by positivity
  exact (mul_le_mul_of_nonneg_right
    ((le_abs_self C₁).trans (le_add_of_nonneg_right zero_le_one)) ht).trans
    ((le_div_iff₀' hd).mp (min_le_right _ _))

def scale (n : ℕ) (p : ℝ) (hp : 1 < p) (τ ξ R : ℝ) : ℝ :=
  (τ*ξ*R^n) ^ (nu n p hp)⁻¹

theorem scale_eq (hν : 0 < nu n p hp) (hτ : 0 < τ) (hx : 0 < ξ) (hr : 0 < R) :
    0 < scale n p hp τ ξ R ∧ scale n p hp τ ξ R ^ nu n p hp = τ*ξ*R^n ∧
      ∀ l : ℝ, 0 < l → l ^ nu n p hp = τ*ξ*R^n → l = scale n p hp τ ξ R := by
  have h : 0 < τ*ξ*R^n := by positivity
  have hl : 0 < scale n p hp τ ξ R := Real.rpow_pos_of_pos h _
  have he : scale n p hp τ ξ R ^ nu n p hp = τ*ξ*R^n :=
    Real.rpow_inv_rpow h.le hν.ne'
  exact ⟨hl,he,fun l hpos hval =>
    (Real.rpow_left_inj hpos.le hl.le hν.ne').mp (hval.trans he.symm)⟩

theorem scale_ratio (hν : 0 < nu n p hp) (hτ : 0 < τ) (hx : 0 < ξ) (hr : 0 < R) :
    (scale n p hp τ ξ R / R) ^ nu n p hp = τ*ξ*R^(alpha p hp + 2) := by
  obtain ⟨hl,he,_⟩ := scale_eq hν hτ hx hr
  have hdim : alpha p hp + 2 = (n : ℝ) - nu n p hp := by unfold nu; ring
  rw [Real.div_rpow hl.le hr.le,he,hdim,Real.rpow_sub hr,Real.rpow_natCast,mul_div_assoc]

theorem scale_le (hν : 0 < nu n p hp) (hτ : 0 < τ) (hκ : 0 < κ) (hx : 0 < ξ)
    (hr : 0 < R) (hsize : ξ*R^(alpha p hp + 2) ≤ κ^(nu n p hp)/τ) :
    scale n p hp τ ξ R ≤ κ*R := by
  have hl := (scale_eq hν hτ hx hr).1
  apply (div_le_iff₀ hr).mp
  apply (Real.rpow_le_rpow_iff (div_pos hl hr).le hκ.le hν).mp
  rw [scale_ratio hν hτ hx hr,mul_assoc]
  exact (le_div_iff₀' hτ).mp hsize

end Strauss.High.Grid
end
