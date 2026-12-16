module

public import Strauss.High.ConeFrequencies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two post-integration estimates from the spherical integral in Section 2.2, and their sum. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

def annulusWeight (μ k D R t r : ℝ) (j : ℤ) : ℝ :=
  let N := (2:ℝ)^j
  N^(2*μ)*(1+N)^(-D)*
    (if r ≤ t then (1+N*(t-r))^(μ-k)*(1+N*t)^(-μ)
     else (1+N*R)^k*(1+N*r)^(-μ))

theorem annulus_weight_le (hm : 0 < μ) (hl : 0 ≤ ℓ) (hl' : ℓ < μ) (hk : 2*μ < k)
    (hD : 2*μ+k+1 < D) (ht : 0 ≤ t) (hr : 0 ≤ r) (hx : r ≤ t+R) (j : ℤ) :
    annulusWeight μ k D R t r j ≤
      max (2^μ) (2^μ*(1+R)^k*(1+R)^ℓ)*((1+t+r)^(-μ)*(1+|t-r|)^(-ℓ))*
        dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
  have hdf : 0 ≤ dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
    unfold dyadicFactor
    split <;> positivity
  have hd : 0 ≤ (1+t+r)^(-μ)*(1+|t-r|)^(-ℓ) := by positivity
  by_cases h : r ≤ t
  · simp only [annulusWeight, ite_eq_left h]
    exact (inner_frequency j hr h hm.le hl (by linarith : ℓ ≤ k-μ) (by linarith : 0 ≤ D)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hd) hdf)
  · simp only [annulusWeight, ite_eq_right h]
    exact (outer_frequency j ht (not_le.mp h) hx hm.le hl (by linarith : 0 ≤ k)
      (by linarith : 0 ≤ D)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hd) hdf)

theorem annulus_sum (hm : 0 < μ) (hl : 0 ≤ ℓ) (hl' : ℓ < μ) (hk : 2*μ < k)
    (hD : 2*μ+k+1 < D) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ∀ r ≥ 0, r ≤ t+R →
      ∀ {E : Type} [SeminormedAddCommGroup E] {u : ℤ → E} {w : E},
      HasSum u w → (∀ j, ‖u j‖ ≤ A*annulusWeight μ k D R t r j) →
      ‖w‖ ≤ C*(1+t+r)^(-μ)*(1+|t-r|)^(-ℓ) := by
  let c := max (2^μ) (2^μ*(1+R)^k*(1+R)^ℓ)
  let s := μ-ℓ
  let d := 2*μ+k-D
  have hs : 0 < s := sub_pos.mpr hl'
  have hd : d < 0 := by unfold d; linarith
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ : 0 < 1-(2:ℝ)^(-s) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hs))
  have h₂ : 0 < 1-(2:ℝ)^d := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hd)
  refine ⟨A*c*(1/(1-2^(-s))+2^d/(1-2^d)), by positivity, ?_⟩
  intro t ht r hr hx E _ u w hsum hu
  let W := (1+t+r)^(-μ)*(1+|t-r|)^(-ℓ)
  have h (j : ℤ) : ‖u j‖ ≤ (A*(c*W))*dyadicFactor s d j := by
    rw [mul_assoc A]
    exact (hu j).trans (mul_le_mul_of_nonneg_left (annulus_weight_le hm hl hl' hk hD ht hr hx j) hA)
  exact (dyadic_norm_bound hs hd hsum h).trans_eq (by unfold W; ring)

end Strauss.High.Grid
end
