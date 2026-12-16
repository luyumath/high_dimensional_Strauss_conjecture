module

public import Strauss.High.RadialPhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two radial estimates for each angular direction. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped FourierTransform RealInnerProductSpace
variable {k j : ℕ} {a : ℝ → ℂ} {A u : ℝ}


theorem radialIntegral_weighted (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Icc (1/2) 2)
    (hb : ∀ j ≤ k, ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a ρ‖ ≤ A) (u : ℝ) :
    (1+|u|)^k * ‖radialIntegral u a‖ ≤ (2:ℝ)^k * (3/2 * A) := by
  by_cases h : |u| ≤ 1
  · have h₀ := radialIntegral_pow_le ha hs (hb 0 (Nat.zero_le _)) u
    rw [pow_zero, one_mul] at h₀
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1+|u| ≤ 2) k)
      h₀ (norm_nonneg _) (by positivity)
  · have hp := radialIntegral_pow_le ha hs (hb k le_rfl) u
    calc
      _ ≤ (2*|u|)^k * ‖radialIntegral u a‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (norm_nonneg _)
      _ = (2:ℝ)^k * (|u|^k * ‖radialIntegral u a‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

theorem radialIntegral_le {N : ℝ} (hN : 0 ≤ N) (ha : ContDiff ℝ ∞ a)
    (hs : tsupport a ⊆ Icc (1/2) 2)
    (hb : ∀ j ≤ k, ∀ ρ ∈ Icc (1/2 : ℝ) 2, ‖iteratedDeriv j a ρ‖ ≤ A) (z : ℝ) :
    ‖radialIntegral (N*z) a‖ ≤ (2:ℝ)^k * (3/2 * A) * (1+N*|z|)^(-(k:ℝ)) := by
  have h := radialIntegral_weighted ha hs hb (N*z)
  rw [abs_mul, abs_of_nonneg hN, mul_comm] at h
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr h

end Strauss.High.Grid
end
