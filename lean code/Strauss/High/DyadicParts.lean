module

public import Strauss.High.DyadicWeights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Frequency factors inside and outside the cone before taking a common majorant. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem inside_low (hN : 0 < N) (hN' : N ≤ 1) (hm : 0 ≤ μ) (hl : 0 ≤ ℓ)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    N^(2*μ)*(1+N)^(-D)*((1+N*s)^(-μ)*(1+N*d)^(-ℓ)) ≤
      ((1+s)^(-μ)*(1+d)^(-ℓ))*N^(μ-ℓ) := by
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hN.le)
    (neg_nonpos.mpr hD)
  have h₂ := mul_le_mul (low_shift hN hN' hs hm) (low_shift hN hN' hd hl)
    (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ N^(2*μ)) h₁) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [show μ-ℓ = 2*μ + -μ + -ℓ by ring, Real.rpow_add hN, Real.rpow_add hN]
  ring

theorem inside_high (hN : 1 ≤ N) (hm : 0 ≤ μ) (hl : 0 ≤ ℓ)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    N^(2*μ)*(1+N)^(-D)*((1+N*s)^(-μ)*(1+N*d)^(-ℓ)) ≤
      ((1+s)^(-μ)*(1+d)^(-ℓ))*N^(2*μ-D) := by
  have hN₀ : 0 < N := by linarith
  have h₁ : (1+N)^(-D) ≤ N^(-D) :=
    Real.rpow_le_rpow_of_nonpos hN₀ (by linarith) (by linarith)
  have h₂ := mul_le_mul (high_shift hN hs hm) (high_shift hN hd hl)
    (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ N^(2*μ))) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hN₀]
  ring

theorem outside_low (hN : 0 < N) (hN' : N ≤ 1) (hm : 0 ≤ μ) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(1+N*s)^(-μ)) ≤
      ((1+R)^k*(1+s)^(-μ))*N^μ := by
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right hN.le)
    (neg_nonpos.mpr hD)
  have h₂ := mul_le_mul (low_outer_weight hN hN' hR hk) (low_shift hN hN' hs hm)
    (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity : 0 ≤ N^(2*μ)) h₁) h₂
    (by positivity) (by positivity)).trans_eq ?_
  have he : N^(2*μ)*N^(-μ) = N^μ := by
    rw [← Real.rpow_add hN, show 2*μ + -μ = μ by ring]
  rw [← he]
  ring

theorem outside_high (hN : 1 ≤ N) (hm : 0 ≤ μ) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(1+N*s)^(-μ)) ≤
      ((1+R)^k*(1+s)^(-μ))*N^(2*μ+k-D) := by
  have hN₀ : 0 < N := by linarith
  have h₁ : (1+N)^(-D) ≤ N^(-D) :=
    Real.rpow_le_rpow_of_nonpos hN₀ (by linarith) (by linarith)
  have h₂ := mul_le_mul (high_outer_weight hN hR hk) (high_shift hN hs hm)
    (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ N^(2*μ))) h₂
    (by positivity) (by positivity)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hN₀, Real.rpow_add hN₀]
  ring

end Strauss.High.Grid
end
