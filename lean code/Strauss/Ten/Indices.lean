module

public import Strauss.Parameters
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Strauss.Ten

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

/-- Lemma 5.4 (1). Keep the reciprocal formula for the later frequency estimates. -/
theorem one_div_rho0 :
    1 / rho0 p h₂ h₃ = 1 / 2 - (p + 1) / (10 * p) := by
  rw [rho0, one_div, inv_inv]

/-- Lemma 5.4 (1), including the first identity in (5.8). -/
theorem spatialIndices :
    2 < rho0 p h₂ h₃ ∧ rho0 p h₂ h₃ < rho1 p h₂ h₃ ∧
    (p - 1) / rho1 p h₂ h₃ + 1 / rho0 p h₂ h₃ = 1 / 2 ∧
    1 / rho1 p h₂ h₃ ≤ 3 / 20 ∧
    10 * (1 / rho0 p h₂ h₃ - 1 / rho1 p h₂ h₃) = s p h₂ h₃ - 1 / 6 := by
  have hp : 0 < p := by linarith
  have hm : 0 < p - 1 := by linarith
  have ha : 0 < p + 1 := by linarith
  have hr₁ : 0 < rho1 p h₂ h₃ := by unfold rho1; positivity
  have hfrac : (p - 1) / rho1 p h₂ h₃ = (p + 1) / (10 * p) := by
    unfold rho1
    field_simp
  have hsum : (p - 1) / rho1 p h₂ h₃ + 1 / rho0 p h₂ h₃ = 1 / 2 := by
    rw [hfrac, one_div_rho0]
    ring
  have hgap : 10 * (1 / rho0 p h₂ h₃ - 1 / rho1 p h₂ h₃) = s p h₂ h₃ - 1 / 6 := by
    calc
      _ = 5 - (p + 1) / p - (p + 1) / (p * (p - 1)) := by
        rw [one_div_rho0, rho1]
        field_simp
        ring
      _ = 4 - 2 / (p - 1) := by field_simp; ring
      _ = _ := by rw [s_eq_sCrit]; unfold sCrit alpha; ring
  have hgap_pos : 0 < s p h₂ h₃ - 1 / 6 := by
    have h : 2 / (p - 1) < 4 := (div_lt_iff₀ hm).2 (by linarith)
    unfold s
    linarith
  have hpos : 0 < 1 / rho0 p h₂ h₃ := by
    rw [one_div_rho0]
    exact sub_pos.mpr ((div_lt_iff₀ (by positivity)).2 (by linarith))
  have hhalf : 1 / rho0 p h₂ h₃ < 1 / 2 := by
    rw [one_div_rho0]
    exact sub_lt_self _ (by positivity)
  refine ⟨lt_of_one_div_lt_one_div (by simpa [one_div] using hpos) hhalf,
    lt_of_one_div_lt_one_div hr₁ (by linarith only [hgap, hgap_pos]), hsum, ?_, hgap⟩
  calc
    _ = (1 + 1 / p) / (10 * (p - 1)) := by unfold rho1; field_simp
    _ ≤ 3 / 20 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith [one_div_le_one_div_of_le (by norm_num) h₂]

/-- Lemma 5.4 (2). The full regularity interval, including the integer order. -/
theorem s_bounds : 13 / 6 ≤ s p h₂ h₃ ∧ s p h₂ h₃ ≤ 19 / 6 := by
  have h₁ : 1 ≤ p - 1 := by linarith
  have h₂' : p - 1 ≤ 2 := by linarith
  have hm : 0 < p - 1 := by linarith
  have hu := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one h₁
  have hl := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hm h₂'
  unfold s
  constructor <;> linarith

/-- (5.9). The lower bound is uniform and strictly positive. -/
theorem s_margin :
    p + 1 / 2 - s p h₂ h₃ = (p - 1) + 2 / (p - 1) - 8 / 3 ∧
    2 * Real.sqrt 2 - 8 / 3 ≤ p + 1 / 2 - s p h₂ h₃ ∧
    0 < 2 * Real.sqrt 2 - 8 / 3 := by
  have hm : 0 < p - 1 := by linarith
  have he : p + 1 / 2 - s p h₂ h₃ = (p - 1) + 2 / (p - 1) - 8 / 3 := by
    unfold s
    ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    field_simp
    nlinarith only [sq_nonneg (p - 1 - Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · have h : 4 / 3 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

/-- Lemma 5.4 (3). The admissibility inequality is strict even at the endpoints. -/
theorem waveIndices :
    1 / p + 10 / rho0 p h₂ h₃ = 4 ∧
    2 / p < 9 * (1 / 2 - 1 / rho0 p h₂ h₃) := by
  have hp : 0 < p := by linarith
  have hscale : 10 / rho0 p h₂ h₃ = 4 - 1 / p := by
    calc
      _ = 10 * (1 / rho0 p h₂ h₃) := by ring
      _ = _ := by rw [one_div_rho0]; field_simp; ring
  refine ⟨by linarith, ?_⟩
  rw [one_div_rho0]
  have h : 20 < 9 * (p + 1) := by linarith
  field_simp
  linarith only [h]

/-- Lemma 5.4, conditions (5.4) and (5.8) with γ = 1/6. -/
theorem tenIndices :
    2 < rho0 p h₂ h₃ ∧ rho0 p h₂ h₃ < rho1 p h₂ h₃ ∧
    (p - 1) / rho1 p h₂ h₃ + 1 / rho0 p h₂ h₃ = 1 / 2 ∧
    1 / rho1 p h₂ h₃ < 1 / 6 ∧
    13 / 6 ≤ s p h₂ h₃ ∧ s p h₂ h₃ ≤ 19 / 6 ∧ (19 : ℝ) / 6 < 4 ∧
    0 < s p h₂ h₃ ∧ s p h₂ h₃ < min 4 (p + 1 / 2) ∧
    10 * (1 / rho0 p h₂ h₃ - 1 / rho1 p h₂ h₃) = s p h₂ h₃ - 1 / 6 ∧
    1 / p + 10 / rho0 p h₂ h₃ = 4 ∧
    2 / p ≤ 9 * (1 / 2 - 1 / rho0 p h₂ h₃) := by
  obtain ⟨hr, hr', hsum, hrec, hgap⟩ := spatialIndices p h₂ h₃
  obtain ⟨hl, hu⟩ := s_bounds p h₂ h₃
  obtain ⟨_, hm, hpos⟩ := s_margin p h₂ h₃
  obtain ⟨hscale, hadm⟩ := waveIndices p h₂ h₃
  exact ⟨hr, hr', hsum, by linarith, hl, hu, by norm_num, by linarith,
    lt_min (by linarith) (by linarith), hgap, hscale, hadm.le⟩

end Strauss.Ten
