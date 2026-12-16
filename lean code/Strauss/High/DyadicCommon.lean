module

public import Strauss.High.DyadicParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common summable frequency majorant on the two regions. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem dyadic_inside (j : ℤ) (hm : 0 ≤ μ) (hl : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (hs : 0 ≤ s) (hd : 0 ≤ d) :
    let N := (2:ℝ)^j
    N^(2*μ)*(1+N)^(-D)*((1+N*s)^(-μ)*(1+N*d)^(-ℓ)) ≤
      ((1+s)^(-μ)*(1+d)^(-ℓ))*dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
  intro N
  by_cases hj : j ≤ 0
  · rw [dyadicFactor, ite_eq_left hj]
    have hN : N ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hj
    exact inside_low (by unfold N; positivity) hN hm hl hD hs hd
  · rw [dyadicFactor, ite_eq_right hj]
    have hN : 1 ≤ N := one_le_zpow₀ (by norm_num) (by omega)
    exact (inside_high hN hm hl hD hs hd).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN (by linarith))
        (by positivity))

theorem dyadic_outside (j : ℤ) (hm : 0 ≤ μ) (hl : 0 ≤ ℓ) (hk : 0 ≤ k)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hs : 0 ≤ s) :
    let N := (2:ℝ)^j
    N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(1+N*s)^(-μ)) ≤
      ((1+R)^k*(1+s)^(-μ))*dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
  intro N
  by_cases hj : j ≤ 0
  · rw [dyadicFactor, ite_eq_left hj]
    have hN₀ : 0 < N := by unfold N; positivity
    have hN : N ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hj
    exact (outside_low hN₀ hN hm hk hD hR hs).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hN₀ hN (by linarith))
        (by positivity))
  · rw [dyadicFactor, ite_eq_right hj]
    have hN : 1 ≤ N := one_le_zpow₀ (by norm_num) (by omega)
    exact outside_high hN hm hk hD hR hs

end Strauss.High.Grid
end
