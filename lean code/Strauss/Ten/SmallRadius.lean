module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The radius and smallness threshold in §5.3, including zero data. -/

@[expose] public noncomputable section
namespace Strauss.Ten

def ballRadius (C₀ ε D : ℝ) : ℝ := 2 * C₀ * ε * D

def radiusLimit (p C₀ C₁ C₂ : ℝ) : ℝ :=
  min ((2 * C₀ * C₁) ^ (-(1 / (p-1)))) ((1/2) * (2 * C₀ * C₂) ^ (-(1 / (p-1))))

def epsilonLimit (p C₀ C₁ C₂ D : ℝ) : ℝ :=
  radiusLimit p C₀ C₁ C₂ / (1 + 2 * C₀ * D)

variable {p C₀ C₁ C₂ M ε D : ℝ}

theorem radiusLimit_pos (p : ℝ) (h₀ : 0 < C₀) (h₁ : 0 < C₁) (h₂ : 0 < C₂) :
    0 < radiusLimit p C₀ C₁ C₂ := by
  apply lt_min <;> positivity

theorem epsilonLimit_pos (p : ℝ) (h₀ : 0 < C₀) (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (hD : 0 ≤ D) : 0 < epsilonLimit p C₀ C₁ C₂ D :=
  div_pos (radiusLimit_pos p h₀ h₁ h₂) (by positivity)

theorem ballRadius_le (h₀ : 0 < C₀) (hD : 0 ≤ D) (he : 0 < ε)
    (he' : ε < epsilonLimit p C₀ C₁ C₂ D) :
    0 ≤ ballRadius C₀ ε D ∧ ballRadius C₀ ε D ≤ radiusLimit p C₀ C₁ C₂ := by
  have h := (lt_div_iff₀ (by positivity : 0 < 1 + 2*C₀*D)).mp he'
  unfold ballRadius
  constructor
  · positivity
  · linarith

theorem radius_power_le {A : ℝ} (hp : 1 < p) (h₀ : 0 < C₀) (hA : 0 < A)
    (hM : 0 ≤ M) (hm : M ≤ (2 * C₀ * A) ^ (-(1 / (p-1)))) :
    C₀ * A * M ^ (p-1) ≤ 1/2 := by
  have hq := sub_pos.mpr hp
  have hB : 0 < 2 * C₀ * A := by positivity
  have h := Real.rpow_le_rpow hM hm hq.le
  rw [← Real.rpow_mul hB.le,show -(1 / (p-1)) * (p-1) = -1 by field_simp,
    Real.rpow_neg_one] at h
  refine (mul_le_mul_of_nonneg_left h (mul_pos h₀ hA).le).trans_eq ?_
  field_simp

theorem contraction_radius_bounds (hp : 1 < p) (h₀ : 0 < C₀) (h₁ : 0 < C₁) (h₂ : 0 < C₂)
    (hM : 0 ≤ M) (hm : M ≤ radiusLimit p C₀ C₁ C₂) :
    C₀ * C₁ * M ^ (p-1) ≤ 1/2 ∧ C₀ * C₂ * (2*M) ^ (p-1) ≤ 1/2 := by
  have h := le_min_iff.mp hm
  refine ⟨radius_power_le hp h₀ h₁ hM h.1,
    radius_power_le hp h₀ h₂ (mul_nonneg zero_le_two hM) ?_⟩
  linarith [h.2]

theorem radius_invariant (hp : 1 < p) (hM : 0 ≤ M)
    (h : C₀ * C₁ * M ^ (p-1) ≤ 1/2) :
    M/2 + C₀ * C₁ * M ^ p ≤ M := by
  have he : M ^ p = M ^ (p-1) * M := by
    simpa only [sub_add_cancel,Real.rpow_one] using
      Real.rpow_add_of_nonneg hM (sub_nonneg.mpr hp.le) zero_le_one
  rw [he,← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right h hM]

end Strauss.Ten
