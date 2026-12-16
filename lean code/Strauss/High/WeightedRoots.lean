module

public import Strauss.High.WeightedTime
public import Strauss.High.IncrementRoots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taking the p-th and q-th roots of the weighted increment bound. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ} (s : WeightedCorrectionSequence p hp (weight a b) r σ c C w₀)

theorem WeightedCorrectionSequence.root_bounds {M : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ' : cOne p c / 4 < 1)
    (hM : maxMass (total (weightedExcess p (weight a b) w₀)) ≤ M) (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ≤
      ((minimumWeight a b r T)⁻¹ * (3^p * C) * M)^p⁻¹ * Real.exp (T / p) * (1 - cOne p c / 4)^((j : ℝ) / p) ∧
    ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ≤
      ((minimumWeight a b r T)⁻¹ * (3^p * C) * M)^(q p hp)⁻¹ * Real.exp (T / q p hp) *
        (1 - cOne p c / 4)^((j : ℝ) / q p hp) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p hp)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds hp).1.le⟩
  have hu := norm_nonneg (compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p))
  have hv := norm_nonneg (compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp)))
  have hρ := sub_nonneg.mpr hθ'.le
  have hmin := (minimumWeight_mem (R := r) ha hb (ht.trans htT)).1
  have hA : 0 ≤ (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) := by positivity
  have hM' := (s.initial.mass_nonneg hp (isWeight_weight n ha hb)).trans hM
  have h := (s.timeincrement ha hb hσ hC ht htT j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM (pow_nonneg hρ j)) (Real.exp_pos T).le) hA)
  have h' := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (sq_nonneg σ))).trans h
  exact ⟨geometric_root hA hM' (zero_lt_one.trans hp) hu hρ
    ((le_add_of_nonneg_right (Real.rpow_nonneg hv (q p hp))).trans h'),
    geometric_root hA hM' (zero_lt_one.trans (q_bounds hp).1) hv hρ
    ((le_add_of_nonneg_left (Real.rpow_nonneg hu p)).trans h')⟩

theorem WeightedCorrectionSequence.small_data_increments {D ε : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (hC : 0 < C) (hθ' : cOne p c / 4 < 1) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hM : maxMass (total (weightedExcess p (weight a b) w₀)) ≤ D * ε^p) (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ≤
      ((minimumWeight a b r T)⁻¹ * (3^p * C) * D)^p⁻¹ * ε * Real.exp (T / p) * (1 - cOne p c / 4)^((j : ℝ) / p) ∧
    ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ≤
      ((minimumWeight a b r T)⁻¹ * (3^p * C) * D)^(q p hp)⁻¹ * ε^(p / q p hp) * Real.exp (T / q p hp) *
        (1 - cOne p c / 4)^((j : ℝ) / q p hp) := by
  obtain ⟨h₁,h₂⟩ := s.root_bounds ha hb hσ hC hθ' hM ht htT j
  have hmin := (minimumWeight_mem (R := r) ha hb (ht.trans htT)).1
  have hA : 0 ≤ (minimumWeight a b r T)⁻¹ * ((3 : ℝ)^p * C) * D := by positivity
  rw [← mul_assoc _ D, Real.mul_rpow hA (Real.rpow_nonneg hε p),
      Real.rpow_rpow_inv hε (zero_lt_one.trans hp).ne'] at h₁
  rw [← mul_assoc _ D, Real.mul_rpow hA (Real.rpow_nonneg hε p),
      ← Real.rpow_mul hε, ← div_eq_mul_inv] at h₂
  exact ⟨h₁,h₂⟩

end Strauss.High.Grid
end
