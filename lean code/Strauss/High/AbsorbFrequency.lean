module

public import Strauss.High.RaySchwartz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Rapid decay absorbs every radial frequency factor on the annulus. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped SchwartzMap FourierTransform RealInnerProductSpace
variable {n k m₀ j D : ℕ} {ρ N A B : ℝ} {F : 𝓢(Space n, ℂ)}


theorem absorb_frequency (hN : 0 ≤ N) (hρ : ρ ∈ Icc (1/2 : ℝ) 2)
    (y : sphere (0 : Space n) 1) (D : ℕ) (hj : j ≤ k) :
    (1+N)^D * N^j ≤ 2^(D+k) * (1+‖ρ • (N • (y : Space n))‖)^(D+k) := by
  have hy := mem_sphere_zero_iff_norm.mp y.property
  have hρ₀ : 0 ≤ ρ := by linarith [hρ.1]
  rw [norm_smul, norm_smul, hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN,
    abs_of_nonneg hρ₀, mul_one, ← mul_pow]
  calc
    _ ≤ (1+N)^D * (1+N)^j := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hN (by linarith) _) (by positivity)
    _ = (1+N)^(D+j) := (pow_add _ _ _).symm
    _ ≤ (1+N)^(D+k) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hρ.1) hN]) _

theorem schwartz_ray_bound (F : 𝓢(Space n, ℂ)) (k D : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → ∀ y : sphere (0 : Space n) 1,
      ∀ j ≤ k, ∀ ρ ∈ Icc (1/2 : ℝ) 2,
        (1+N)^D * ‖iteratedDeriv j (fun r : ℝ => F (r • (N • (y : Space n)))) ρ‖ ≤ C := by
  obtain ⟨C, hC, hF⟩ := schwartz_jet_bound F k (D+k)
  refine ⟨2^(D+k) * C, by positivity, ?_⟩
  intro N hN y j hj ρ hρ
  have hm := ray_derivative_le F (N • (y : Space n)) j ρ
  have hy := mem_sphere_zero_iff_norm.mp y.property
  rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg hN] at hm
  let ξ := ρ • (N • (y : Space n))
  calc
    _ ≤ (1+N)^D * (‖iteratedFDeriv ℝ j F ξ‖ * N^j) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1+N)^D * N^j * ‖iteratedFDeriv ℝ j F ξ‖ := by ring
    _ ≤ 2^(D+k) * (1+‖ξ‖)^(D+k) * ‖iteratedFDeriv ℝ j F ξ‖ :=
      mul_le_mul_of_nonneg_right (absorb_frequency hN hρ y D hj) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hF j hj ξ) (by positivity)

end Strauss.High.Grid
end
