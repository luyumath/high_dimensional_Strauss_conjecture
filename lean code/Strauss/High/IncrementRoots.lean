module

public import Strauss.High.TimeIncrement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taking roots in the two summable bounds for a single correction. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}

theorem geometric_root {A M d ρ u : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hd : 0 < d) (hu : 0 ≤ u) (hρ : 0 ≤ ρ)
    (h : u^d ≤ A * (Real.exp T * (ρ^j * M))) :
    u ≤ (A * M) ^ d⁻¹ * Real.exp (T / d) * ρ ^ ((j : ℝ) / d) := by
  have h' := Real.rpow_le_rpow (Real.rpow_nonneg hu d) h (inv_nonneg.mpr hd.le)
  rw [Real.rpow_rpow_inv hu hd.ne',
    show A * (Real.exp T * (ρ^j * M)) = A * M * Real.exp T * ρ^j by ring,
    Real.mul_rpow (by positivity) (pow_nonneg hρ j),
    Real.mul_rpow (mul_nonneg hA hM) (Real.exp_pos T).le,
    ← Real.exp_mul, ← Real.rpow_natCast_mul hρ] at h'
  simpa only [div_eq_mul_inv] using h'

theorem CorrectionSequence.root_bounds {M : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (hθ' : cOne p c / 4 < 1)
    (hM : maxMass (total (excess p w₀)) ≤ M) (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ≤
      (3^p * C * M)^p⁻¹ * Real.exp (T / p) * (1 - cOne p c / 4)^((j : ℝ) / p) ∧
    ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ≤
      (3^p * C * M)^(q p hp)⁻¹ * Real.exp (T / q p hp) *
        (1 - cOne p c / 4)^((j : ℝ) / q p hp) := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal (q p hp)) := ⟨ENNReal.one_le_ofReal.mpr (q_bounds hp).1.le⟩
  have hu := norm_nonneg (compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p))
  have hv := norm_nonneg (compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp)))
  have hρ := sub_nonneg.mpr hθ'.le
  have hA : 0 ≤ (3 : ℝ)^p * C := by positivity
  have hM' := (s.initial.mass_nonneg hp).trans hM
  have h := (s.timeincrement hσ hC ht htT j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hM (pow_nonneg hρ j)) (Real.exp_pos T).le) hA)
  have h' := (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) (sq_nonneg σ))).trans h
  exact ⟨geometric_root hA hM' (zero_lt_one.trans hp) hu hρ
    ((le_add_of_nonneg_right (Real.rpow_nonneg hv (q p hp))).trans h'),
    geometric_root hA hM' (zero_lt_one.trans (q_bounds hp).1) hv hρ
    ((le_add_of_nonneg_left (Real.rpow_nonneg hu p)).trans h')⟩

theorem CorrectionSequence.small_data_increments {D ε : ℝ}
    (hσ : 0 < σ) (hC : 0 < C) (hθ' : cOne p c / 4 < 1) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hM : maxMass (total (excess p w₀)) ≤ D * ε^p) (ht : 0 ≤ t) (htT : t ≤ T) (j : ℕ) :
    ‖compactLp _ (test_slice (s.patch j) t) (ENNReal.ofReal p)‖ ≤
      (3^p * C * D)^p⁻¹ * ε * Real.exp (T / p) * (1 - cOne p c / 4)^((j : ℝ) / p) ∧
    ‖compactLp _ (field_slice (s.patch j) t) (ENNReal.ofReal (q p hp))‖ ≤
      (3^p * C * D)^(q p hp)⁻¹ * ε^(p / q p hp) * Real.exp (T / q p hp) *
        (1 - cOne p c / 4)^((j : ℝ) / q p hp) := by
  obtain ⟨h₁,h₂⟩ := s.root_bounds hσ hC hθ' hM ht htT j
  have hA : 0 ≤ (3 : ℝ)^p * C * D := by positivity
  rw [← mul_assoc _ D, Real.mul_rpow hA (Real.rpow_nonneg hε p),
      Real.rpow_rpow_inv hε (zero_lt_one.trans hp).ne'] at h₁
  rw [← mul_assoc _ D, Real.mul_rpow hA (Real.rpow_nonneg hε p),
      ← Real.rpow_mul hε, ← div_eq_mul_inv] at h₂
  exact ⟨h₁,h₂⟩

end Strauss.High.Grid
end
