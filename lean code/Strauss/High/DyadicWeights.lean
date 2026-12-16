module

public import Strauss.High.DyadicSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weights in the two frequency ranges for the estimate of the free wave. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem low_shift (hN : 0 < N) (hN' : N ≤ 1) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    (1+N*s)^(-a) ≤ N^(-a)*(1+s)^(-a) := by
  rw [← Real.mul_rpow hN.le (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem high_shift (hN : 1 ≤ N) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    (1+N*s)^(-a) ≤ (1+s)^(-a) := by
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by nlinarith) (neg_nonpos.mpr ha)

theorem double_shift (hN : 0 ≤ N) (hs : 0 ≤ s) (hy : 0 ≤ y) (hsy : s ≤ 2*y)
    (ha : 0 ≤ a) : (1+N*y)^(-a) ≤ 2^a*(1+N*s)^(-a) := by
  have h : 1+N*s ≤ 2*(1+N*y) := by nlinarith
  have h' := Real.rpow_le_rpow_of_nonpos (by positivity) h (neg_nonpos.mpr ha)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h'
  rw [← div_eq_inv_mul] at h'
  rw [mul_comm (2^a)]
  exact (div_le_iff₀ (by positivity)).mp h'

theorem outer_gap (ha : 0 ≤ a) (hr : 0 ≤ r) (h : r ≤ R) :
    1 ≤ (1+R)^a*(1+r)^(-a) := by
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, one_le_div (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) ha

theorem low_outer_weight (hN : 0 < N) (hN' : N ≤ 1) (hR : 0 ≤ R) (hk : 0 ≤ k) :
    (1+N*R)^k ≤ (1+R)^k :=
  Real.rpow_le_rpow (by positivity) (by nlinarith) hk

theorem high_outer_weight (hN : 1 ≤ N) (hR : 0 ≤ R) (hk : 0 ≤ k) :
    (1+N*R)^k ≤ N^k*(1+R)^k := by
  have hN₀ : 0 < N := by linarith
  rw [← Real.mul_rpow hN₀.le (by positivity)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hk

end Strauss.High.Grid
end
