module

public import Strauss.High.PowerIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The nonlinear error from adding a nonnegative multiple of Φ. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {a b p r R t T ε m₀ : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {V u k : ℝ × Space n → ℝ} {f g : SpatialTest n}

theorem increment_times_barrier (hp : 1 < p) {A v φ ψ β : ℝ}
    (hA : 0 ≤ A) (ht : 0 ≤ t) (hψ : 0 ≤ ψ) (hφ : 0 ≤ φ) (hβ : 0 ≤ β)
    (heq : φ = t^2*ψ) (hpow : φ^p ≤ ψ) (hv : |v| ≤ A*(1+t)^(-alpha p hp)) :
    |(|v+β*φ|^p) - (|v|^p)| ≤ p*3^(p-1)*(A^(p-1)+1)*(β+β^p)*ψ := by
  have hp₀ : 0 < p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (barrier_times_power hp hA ht hψ heq hv) hβ
  have h₂ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hβ p)
  refine (positive_increment hp v (mul_nonneg hβ hφ)).trans ?_
  rw [Real.mul_rpow hβ hφ, mul_assoc β φ, mul_assoc _ (β+β^p), mul_assoc _ (A^(p-1)+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (add_le_add h₁ h₂).trans ?_
  have h₃ : 0 ≤ β*ψ + β^p*A^(p-1)*ψ := by positivity
  linarith only [h₃]

theorem barrier_increment (hp : 1 < p) (hb : 0 < b) (hbR : b < R) {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ ε ∈ Ioc (0:ℝ) 1, ∀ t ≥ 0, ∀ x : Space n,
      |baseWave V f p ε (t,x)| ≤ A*(1+t)^(-alpha p hp)) :
    let a := alpha p hp
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε ∈ Ioc (0:ℝ) 1, ∀ β ≥ 0, ∀ t ≥ 0, ∀ x : Space n,
      |(|baseWave V f p ε (t,x) + β*barrierPhi a R b (t,x)|^p) -
        (|baseWave V f p ε (t,x)|^p)| ≤ C*(β+β^p)*barrierPsi a R b (t,x) := by
  intro a
  have ha : 0 < a := div_pos zero_lt_two (sub_pos.mpr hp)
  refine ⟨max 1 (p*3^(p-1)*(A^(p-1)+1)), le_max_left _ _, ?_⟩
  intro ε hε β hβ t ht x
  have hψ := (barrierPsi_bounds ha hb hbR (z := (t,x)) ht).1
  have hφ := (barrierPhi_bounds ha hb hbR (z := (t,x)) ht).1
  exact (increment_times_barrier hp hA ht hψ hφ hβ (barrierPhi_eq a R b (t,x))
    (barrierPhi_power_le hp hb hbR ht) (hu ε hε t ht x)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) hψ)

end Strauss.High.Grid
end
