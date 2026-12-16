module

public import Strauss.High.PatchCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Uniform spatial integral bound including the second time derivative. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}
variable {A D τ ξ : ℝ}

open Strauss.Weak

theorem patch_upper (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hκ : 0 < κ) (hR : 0 < R) (hl : 0 < l) (hA : 0 < A) (hD : 0 < D)
    (u : SpacetimeTest n) (t L : ℝ) (z : Space n) (hu : ∀ y, 0 ≤ u y) :
    let hp₁ := one_lt_of_pConf_lt hp
    let v := nu n p hp₁
    (∀ x : Space n,
      u (t,x)+L^2*|dt (dt u) (t,x)| ≤ A*l^v*regRadius l (x-z)^(2-(n : ℝ)) ∧
      ‖field u (t,x)‖ ≤ D*l^v*regRadius l (x-z)^(1-(n : ℝ))) →
    (∀ x, 2*κ*R ≤ ‖x-z‖ → u (t,x) = 0 ∧ dt (dt u) (t,x) = 0) →
    (∫ x, cost p hp₁ R (u (t,x)) (field u (t,x)) + L^2/R^2*|dt (dt u) (t,x)|) ≤
      sliceCoeff n p hp₁ A D κ * l^v := by
  intro hp₁ v h hz
  obtain ⟨_,_,_,hq,_,_,hp',hq',ep,eq⟩ := highIndices n p hn hp
  have hn₀ : 0 < n := by omega
  have ep' : (n : ℝ) - ((n-2)-v)*p = v := by
    rw [show ((n : ℝ)-2)-v = alpha p hp₁ by unfold v nu; ring]
    exact ep
  have eq' : (n : ℝ) - ((n-1)-v)*q p hp₁ = v := by
    rw [show ((n : ℝ)-1)-v = alpha p hp₁ + 1 by unfold v nu; ring]
    exact eq
  have h₁ := power_integral hn₀ hA hl (zero_lt_one.trans hp₁)
    ((lt_add_of_pos_right _ zero_lt_one).trans hp') ep' z (fun x => u (t,x)) (fun x => hu _) (by
      intro x
      rw [neg_sub]
      exact (le_add_of_nonneg_right (mul_nonneg (sq_nonneg L) (abs_nonneg _))).trans (h x).1)
  have h₂ := power_integral hn₀ hD hl (zero_lt_one.trans hq)
    hq' eq' z (fun x => ‖field u (t,x)‖) (fun _ => norm_nonneg _) (by
      intro x
      rw [neg_sub]
      exact (h x).2)
  have h₃ := linear_integral (ν := v) hn hA hl (by positivity : 0 < 2*κ*R) z
    (fun x => u (t,x) + L^2*|dt (dt u) (t,x)|)
    (fun x => add_nonneg (hu _) (by positivity)) (fun x => (h x).1) (by
      intro x hx
      obtain ⟨h₀,ht⟩ := hz x hx
      rw [h₀,ht,abs_zero,mul_zero,add_zero])
  rw [patch_cost_eq]
  refine (add_le_add (add_le_add h₁ h₂) (div_le_div_of_nonneg_right h₃ (sq_nonneg R))).trans_eq ?_
  unfold sliceCoeff
  field_simp

theorem patch_volume_factor (n : ℕ) (z : Fin n → ℤ) (hR : 0 < R)
    {v : ℝ} (heq : l^v = τ*ξ*R^n) (C : ℝ) :
    C*l^v = C*τ/2^n * (ξ*volume.real (cube R z)) := by
  rw [cube_volume hR, heq, mul_pow]
  field_simp

end Strauss.High.Grid
end
