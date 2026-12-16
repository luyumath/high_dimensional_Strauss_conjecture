module

public import Strauss.Ten.WaveBesov

/-! The free term of (tenlinear), retaining the data square sum before Sobolev comparison. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



theorem block_data_sq (a b : ℝ≥0∞) :
    (2*a + b) ^ 2 ≤ 3 ^ 2 * (a ^ 2 + b ^ 2) := by
  have hm : 2*a + b ≤ 3 * max a b := by
    refine (add_le_add (mul_le_mul_right (le_max_left a b) 2) (le_max_right a b)).trans_eq ?_
    ring
  refine (pow_le_pow_left₀ bot_le hm 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_right ?_ _
  rcases le_total a b with h|h
  · rw [max_eq_right h]
    exact le_add_self
  · rw [max_eq_left h]
    exact le_self_add

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem wave_block_sq (h k : L2 10) (j : ℕ) :
    waveMixed (fun t ↦ wave t (blockTwo j h) (blockTwo j k))
        (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ^ 2 ≤
      (ENNReal.ofReal (freeCost p h₂ h₃) * 3) ^ 2 *
        ((ENNReal.ofReal (dyadic 1 j)) ^ 2 * ‖blockTwo j h‖ₑ ^ 2 + ‖blockTwo j k‖ₑ ^ 2) := by
  have hw := (wave_mixed_bound p h₂ h₃ (blockTwo j h) (blockTwo j k) (μ := forwardTime)
    Measure.restrict_le_self).trans (mul_le_mul_right (add_le_add_left (gradient_blockTwo j h) _) _)
  refine (pow_le_pow_left₀ bot_le hw 2).trans ?_
  rw [mul_pow,mul_pow,mul_assoc 2, mul_assoc (_ ^ 2) (3 ^ 2), ← mul_pow (ENNReal.ofReal (dyadic 1 j))]
  exact mul_le_mul_right (block_data_sq _ _) _

theorem wave_data_sq (σ : ℝ) (h k : L2 10) :
    waveBesov (fun t ↦ wave t h k) σ (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ^ 2 ≤
      (ENNReal.ofReal (freeCost p h₂ h₃) * 3) ^ 2 * dataFreqSq σ h k := by
  refine (pow_le_pow_left₀ bot_le (waveBesov_free_blocks h k σ
    (time_two_le p h₂) ENNReal.ofReal_ne_top) 2).trans ?_
  rw [eFreqNorm_sq,dataFreqSq,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun j ↦ ?_
  rw [mul_left_comm (_ ^ 2)]
  exact mul_le_mul_right (wave_block_sq p h₂ h₃ h k j) _

theorem free_besov (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h k : L2 10,
      waveBesov (fun t ↦ wave t h k) σ (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
        ENNReal.ofReal C * (eHsNorm (σ+1) h + eHsNorm σ k) := by
  obtain ⟨A,hA,ha⟩ := exists_blockCost 10 (σ+1)
  obtain ⟨B,hB,hb⟩ := exists_blockCost 10 σ
  have hc := freeCost_pos p h₂ h₃
  refine ⟨freeCost p h₂ h₃ * 3 * max A B, by positivity, fun h k ↦ ?_⟩
  have hw := (wave_data_sq p h₂ h₃ σ h k).trans (mul_le_mul_right (dataFreqSq_bound σ h k) _)
  rw [← mul_pow,ENNReal.pow_le_pow_left_iff two_ne_zero] at hw
  refine hw.trans ?_
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul hc.le,ENNReal.ofReal_ofNat,
    mul_assoc _ (ENNReal.ofReal (max A B)), mul_add (ENNReal.ofReal (max A B))]
  exact mul_le_mul_right (add_le_add
    ((ha h).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left A B)) _))
    ((hb k).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right A B)) _))) _

end Strauss.Ten
