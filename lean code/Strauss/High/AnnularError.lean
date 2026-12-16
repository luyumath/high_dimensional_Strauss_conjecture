module

public import Strauss.High.InnerGradient
public import Strauss.High.CutAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The cutoff error is bounded uniformly before the length scale is chosen. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R κ B b p : ℝ}

theorem annular_error (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hB : 0 < B)
    (hb : 0 < b) (hk : 5*B*κ^2 ≤ 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ R L l t₀ t : ℝ, 0 < R → 0 < l → l ≤ κ*R →
      ∀ x : Space n, κ*R ≤ ‖x‖ → ‖x‖ ≤ 2*κ*R →
        let g := innerCorrection (n := n) (alpha p hp) B b R L l t₀ t
        |cutError (spaceCut hκ R) g x| ≤ C₁ * l^(nu n p hp) / R^n := by
  obtain ⟨C,hC,hθ⟩ := theta_derivatives n hκ
  refine ⟨cutCoeff n b κ C, ?_, ?_⟩
  · unfold cutCoeff
    positivity
  intro R L l t₀ t hR hl hsmall x hlo hx
  have hg := annular_inner hn hp hκ hB hb hk hR hl hsmall hlo hx L t₀ t
  exact (abs_cutError_le hC hR _ _ x (hθ R hR x) hg).trans_eq (cut_scaling n hR b κ C _)

theorem error_at_scale {ξ τ C₁ : ℝ} {hp : 1 < p} (hν : 0 < nu n p hp)
    (hτ : 0 < τ) (hc : C₁*τ ≤ 1/6) (hξ : 0 < ξ) (hR : 0 < R) :
    C₁ * (scale n p hp τ ξ R)^(nu n p hp) / R^n ≤ ξ/6 := by
  rw [(scale_eq hν hτ hξ hR).2.1, ← mul_assoc C₁, mul_div_cancel_right₀ _
    (pow_ne_zero n hR.ne'), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hc hξ.le).trans_eq (by ring)

end Strauss.High.Grid
end
