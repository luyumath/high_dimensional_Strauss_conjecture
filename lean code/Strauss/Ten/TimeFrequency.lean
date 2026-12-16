module

public import Strauss.Ten.FreqMixed

/-! Time and the inhomogeneous square sum, including equality at p = 2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem mixed_eFreqNorm_two (σ : ℝ) {b : ℕ → X → ℝ≥0∞}
    (hb : ∀ j, AEMeasurable (b j) μ) :
    eLpNorm (fun t ↦ eFreqNorm σ (fun j ↦ b j t)) 2 μ =
      eFreqNorm σ (fun j ↦ eLpNorm (b j) 2 μ) := by
  unfold eFreqNorm
  rw [eLpNorm_lqNorm_eq_lqNorm_eLpNorm (g := fun j t ↦ ENNReal.ofReal (dyadic σ j) * b j t)
    two_ne_zero (by norm_num) (fun j ↦ aemeasurable_const.mul (hb j))]
  simp only [eLpNorm_const_mul_ennreal_of_pos (by norm_num : (0:ℝ≥0∞) < 2)]

theorem eFreqNorm_mixed_one (σ : ℝ) {b : ℕ → X → ℝ≥0∞}
    (hb : ∀ j, AEMeasurable (b j) μ) :
    eFreqNorm σ (fun j ↦ eLpNorm (b j) 1 μ) ≤
      eLpNorm (fun t ↦ eFreqNorm σ (fun j ↦ b j t)) 1 μ := by
  refine le_trans (le_of_eq ?_) (lqNorm_eLpNorm_le_eLpNorm_lqNorm
    (g := fun j t ↦ ENNReal.ofReal (dyadic σ j) * b j t)
    one_ne_zero (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun j ↦ aemeasurable_const.mul (hb j)))
  simp only [eFreqNorm, eLpNorm_const_mul_ennreal_of_pos zero_lt_one]

theorem eFreqNorm_mono (σ : ℝ) {a b : ℕ → ℝ≥0∞} (hab : ∀ j, a j ≤ b j) :
    eFreqNorm σ a ≤ eFreqNorm σ b :=
  ENNReal.lqNorm_mono fun j ↦ mul_le_mul_right (hab j) _

theorem eFreqNorm_mul (σ : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :
    eFreqNorm σ (fun j ↦ c * a j) = c * eFreqNorm σ a := by
  unfold eFreqNorm
  rw [← ENNReal.lqNorm_const_mul]
  exact congrArg _ (funext fun j ↦ mul_left_comm _ _ _)

theorem eFreqNorm_add_le (σ : ℝ) (a b : ℕ → ℝ≥0∞) :
    eFreqNorm σ (fun j ↦ a j + b j) ≤ eFreqNorm σ a + eFreqNorm σ b := by
  simp only [eFreqNorm, mul_add]
  exact ENNReal.lqNorm_add_le (by norm_num) _ _

end Strauss.Ten
