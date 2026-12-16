module

public import Strauss.High.DyadicCommon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the angular integral bound to one common estimate on each frequency annulus. -/

@[expose] public section
noncomputable section
open Set Filter Topology Metric

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

theorem inner_frequency (j : ℤ) (hr : 0 ≤ r) (hrt : r ≤ t)
    (hm : 0 ≤ μ) (hl : 0 ≤ ℓ) (hlk : ℓ ≤ k-μ) (hD : 0 ≤ D) :
    let N := (2:ℝ)^j
    N^(2*μ)*(1+N)^(-D)*((1+N*(t-r))^(μ-k)*(1+N*t)^(-μ)) ≤
      (2^μ*((1+t+r)^(-μ)*(1+|t-r|)^(-ℓ)))*dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
  intro N
  have hN : 0 < N := by unfold N; positivity
  have ht := hr.trans hrt
  have htr := sub_nonneg.mpr hrt
  have h₁ := double_shift hN.le (add_nonneg ht hr) ht (by linarith) hm
  have h₂ : (1+N*(t-r))^(μ-k) ≤ (1+N*(t-r))^(-ℓ) :=
    Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (mul_nonneg hN.le htr))
      (by linarith)
  have hd := dyadic_inside j hm hl (by linarith : 0 ≤ k) hD (add_nonneg ht hr) htr
  rw [abs_of_nonneg htr, add_assoc (1:ℝ) t r, mul_assoc (2^μ)]
  calc
    _ ≤ N^(2*μ)*(1+N)^(-D)*((1+N*(t-r))^(-ℓ)*(2^μ*(1+N*(t+r))^(-μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (by positivity) (by positivity)) (by positivity)
    _ = 2^μ * (N^(2*μ)*(1+N)^(-D)*((1+N*(t+r))^(-μ)*(1+N*(t-r))^(-ℓ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

theorem outer_frequency (j : ℤ) (ht : 0 ≤ t) (htr : t < r) (hr : r ≤ t+R)
    (hm : 0 ≤ μ) (hl : 0 ≤ ℓ) (hk : 0 ≤ k) (hD : 0 ≤ D) :
    let N := (2:ℝ)^j
    N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(1+N*r)^(-μ)) ≤
      (2^μ*(1+R)^k*(1+R)^ℓ*((1+t+r)^(-μ)*(1+|t-r|)^(-ℓ)))*
        dyadicFactor (μ-ℓ) (2*μ+k-D) j := by
  intro N
  have hN : 0 < N := by unfold N; positivity
  have hr₀ := ht.trans htr.le
  have hR : 0 ≤ R := by linarith
  have h₁ := double_shift hN.le (add_nonneg ht hr₀) hr₀ (by linarith) hm
  have h₂ := outer_gap hl (abs_nonneg (t-r)) (show |t-r| ≤ R by
    rw [abs_of_nonpos (by linarith)]; linarith)
  have hd := dyadic_outside j hm hl hk hD hR (add_nonneg ht hr₀)
  let c := 2^μ*((1+R)^ℓ*(1+|t-r|)^(-ℓ))
  have hc : 0 ≤ c := by unfold c; positivity
  have h₃ : (1+N*r)^(-μ) ≤ c*(1+N*(t+r))^(-μ) :=
    h₁.trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) h₂) (by positivity))
  calc
    _ ≤ N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(c*(1+N*(t+r))^(-μ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) (by positivity)
    _ = c * (N^(2*μ)*(1+N)^(-D)*((1+N*R)^k*(1+N*(t+r))^(-μ))) := by ring
    _ ≤ c * (((1+R)^k*(1+(t+r))^(-μ))*dyadicFactor (μ-ℓ) (2*μ+k-D) j) :=
      mul_le_mul_of_nonneg_left hd hc
    _ = _ := by unfold c; rw [add_assoc (1:ℝ) t r]; ring

end Strauss.High.Grid
end
