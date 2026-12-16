module

public import Strauss.Ten.TimeHs

/-! The inhomogeneous term of (tenlinear), with ℓ² moved inside the time integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {μ : Measure ℝ} {F : ℝ → L2 n}

theorem measurable_block_square (hF : Integrable F μ) (σ : ℝ) :
    AEMeasurable (fun t ↦ eFreqNorm σ (fun j ↦ ‖blockTwo j (F t)‖ₑ)) μ :=
  aemeasurable_lqNorm_comp (g := fun j t ↦ ENNReal.ofReal (dyadic σ j) * ‖blockTwo j (F t)‖ₑ)
    (fun j ↦ aemeasurable_const.mul (blockTwo_integrable hF j).aestronglyMeasurable.eNorm) 2

theorem block_source_le (hF : Integrable F μ) {C : ℝ}
    (hc : ∀ f : L2 n, eFreqNorm σ (fun j ↦ ‖blockTwo j f‖ₑ) ≤ ENNReal.ofReal C * eHsNorm σ f) :
    eFreqNorm σ (fun j ↦ eLpNorm (fun t ↦ blockTwo j (F t)) 1 μ) ≤
      ENNReal.ofReal C * timeHs σ F μ := by
  refine (waveBesov_source_blocks hF σ).trans ?_
  rw [timeHs,← eLpNorm_const_mul_ennreal_of_pos zero_lt_one]
  refine eLpNorm_mono_eNorm_ae (measurable_block_square hF σ).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simpa only [eNorm_eq_self] using hc (F t)

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem duhamel_besov_blocks {F : ℝ → L2 10} (hF : Integrable F forwardTime) (σ : ℝ) :
    waveBesov (duhamel F) σ (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
      ENNReal.ofReal (freeCost p h₂ h₃) *
        eFreqNorm σ (fun j ↦ eLpNorm (fun t ↦ blockTwo j (F t)) 1 forwardTime) := by
  refine (waveBesov_duhamel_blocks hF σ (time_two_le p h₂) ENNReal.ofReal_ne_top).trans ?_
  rw [← eFreqNorm_mul]
  exact eFreqNorm_mono _ fun j ↦ duhamel_low p h₂ h₃ (blockTwo_integrable hF j)

theorem duhamel_besov (hσ : 0 ≤ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → L2 10, IntegrableHs σ F forwardTime →
      waveBesov (duhamel F) σ (ENNReal.ofReal p) (eRho0 p h₂ h₃) forwardTime ≤
        ENNReal.ofReal C * timeHs σ F forwardTime := by
  obtain ⟨C,hC,hc⟩ := exists_blockCost 10 σ
  have hh := freeCost_pos p h₂ h₃
  refine ⟨freeCost p h₂ h₃ * C,mul_pos hh hC, fun F hF ↦ ?_⟩
  have hi := integrable_of_integrableHs hσ hF
  rw [ENNReal.ofReal_mul hh.le,mul_assoc]
  exact (duhamel_besov_blocks p h₂ h₃ hi σ).trans (mul_le_mul_right (block_source_le hi hc) _)

end Strauss.Ten
