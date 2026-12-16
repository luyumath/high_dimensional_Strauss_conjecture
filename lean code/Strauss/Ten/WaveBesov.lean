module

public import Strauss.Ten.BlockGradient

/-! The time Besov norm of an L² field and the exact two operator reductions of §5.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {μ : Measure ℝ} {a r : ℝ≥0∞}

def waveBesov (G : ℝ → L2 n) (σ : ℝ) (a r : ℝ≥0∞) (μ : Measure ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eFreqNorm σ (fun j ↦ eLpNorm (blockTwo j (G t)) r volume)) a μ

theorem waveBesov_le (G : ℝ → L2 n) (σ : ℝ) (ha : 2 ≤ a) (ha' : a ≠ ⊤) :
    waveBesov G σ a r μ ≤
      eFreqNorm σ (fun j ↦ waveMixed (fun t ↦ blockTwo j (G t)) a r μ) :=
  mixed_eFreqNorm_le σ ha ha' (fun j t ↦ eLpNorm (blockTwo j (G t)) r volume)

theorem waveBesov_two {G : ℝ → L2 n} (hG : AEStronglyMeasurable G μ) (σ : ℝ) :
    waveBesov G σ 2 r μ =
      eFreqNorm σ (fun j ↦ waveMixed (fun t ↦ blockTwo j (G t)) 2 r μ) :=
  mixed_eFreqNorm_two σ (b := fun j t ↦ eLpNorm (blockTwo j (G t)) r volume) fun j ↦
    measurable_spatial ((continuous_blockTwo j).comp_aestronglyMeasurable hG) r

theorem waveBesov_free_blocks (h k : L2 n) (σ : ℝ) (ha : 2 ≤ a) (ha' : a ≠ ⊤) :
    waveBesov (fun t ↦ wave t h k) σ a r μ ≤
      eFreqNorm σ (fun j ↦ waveMixed (fun t ↦ wave t (blockTwo j h) (blockTwo j k)) a r μ) := by
  -- Tonelli gives equality at the time exponent two.
  rcases ha.eq_or_lt with rfl | hlt
  · simpa only [blockTwo_wave] using
      (waveBesov_two (r := r) (μ := μ) (continuous_wave_L2 h k).aestronglyMeasurable σ).le
  simpa only [blockTwo_wave] using
    waveBesov_le (r := r) (μ := μ) (fun t ↦ wave t h k) σ hlt.le ha'

theorem waveBesov_duhamel_blocks {F : ℝ → L2 n} (hF : Integrable F forwardTime)
    (σ : ℝ) (ha : 2 ≤ a) (ha' : a ≠ ⊤) :
    waveBesov (duhamel F) σ a r forwardTime ≤
      eFreqNorm σ (fun j ↦ waveMixed (duhamel fun t ↦ blockTwo j (F t)) a r forwardTime) := by
  refine le_trans (b := eFreqNorm σ (fun j ↦
    waveMixed (fun t ↦ blockTwo j (duhamel F t)) a r forwardTime)) ?_
    (eFreqNorm_mono _ fun j ↦ (waveMixed_congr (blockTwo_duhamel_ae j hF) a r).le)
  rcases ha.eq_or_lt with rfl | hlt
  · exact (waveBesov_two (duhamel_meas hF.aestronglyMeasurable) σ).le
  exact waveBesov_le _ _ hlt.le ha'

theorem waveBesov_source_blocks {F : ℝ → L2 n} (hF : Integrable F μ) (σ : ℝ) :
    eFreqNorm σ (fun j ↦ eLpNorm (fun t ↦ blockTwo j (F t)) 1 μ) ≤
      eLpNorm (fun t ↦ eFreqNorm σ (fun j ↦ ‖blockTwo j (F t)‖ₑ)) 1 μ := by
  refine le_trans ?_ (eFreqNorm_mixed_one σ (b := fun j t ↦ ‖blockTwo j (F t)‖ₑ)
    fun j ↦ (blockTwo_integrable hF j).aestronglyMeasurable.eNorm)
  exact eFreqNorm_mono _ fun j ↦
    (eLpNorm_eNorm _ (blockTwo_integrable hF j).aestronglyMeasurable).symm.le

end Strauss.Ten
