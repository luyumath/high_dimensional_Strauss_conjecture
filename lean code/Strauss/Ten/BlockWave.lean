module

public import Strauss.Ten.DuhamelLow
public import Strauss.Ten.Block

/-! Inhomogeneous projections commute with both operators of (5.11). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {F : ℝ → L2 n} {t : ℝ}

theorem piece_mem_top (j : ℕ) :
    MemLp (fun η : Space n ↦ (piece j η : ℂ)) ⊤ volume := by
  refine memLp_top_of_bound
    (Complex.continuous_ofReal.comp (contDiff_piece j).continuous).aestronglyMeasurable 1
    (.of_forall fun η ↦ ?_)
  simpa only [Complex.norm_real,Real.norm_eq_abs] using abs_piece_le_one j η

def blockTwoCLM (j : ℕ) : L2 n →L[ℂ] L2 n :=
  Lp.fourierMultiplierCLM ℂ (MemLp.toLp _ (piece_mem_top j))

theorem blockTwo_eq (j : ℕ) (f : L2 n) : blockTwo j f = blockTwoCLM j f := by
  apply (Lp.fourierTransformₗᵢ (Space n) ℂ).injective
  apply Lp.ext
  exact (fourier_blockTwo j f).trans
    (Lp.coeFn_fourier_fourierMultiplierCLM_toLp f (piece_mem_top j)).symm

theorem continuous_blockTwo (j : ℕ) : Continuous (blockTwo (n := n) j) := by
  rw [show blockTwo (n := n) j = ⇑(blockTwoCLM j) from funext (blockTwo_eq j)]
  exact (blockTwoCLM j).continuous

theorem blockTwo_integrable {μ : Measure ℝ} (hF : Integrable F μ) (j : ℕ) :
    Integrable (fun t ↦ blockTwo j (F t)) μ := by
  simp_rw [blockTwo_eq]
  exact (blockTwoCLM j).integrable_comp hF

theorem blockTwo_wave (j : ℕ) (t : ℝ) (h k : L2 n) :
    blockTwo j (wave t h k) = wave t (blockTwo j h) (blockTwo j k) := by
  simp only [wave_eq_propagators,blockTwo_eq,blockTwoCLM,map_add,
    fourierMultiplierCLM_waveCosPropagator_apply,fourierMultiplierCLM_waveSinPropagator_apply]

theorem blockTwo_duhamel (j : ℕ) (hF : IntervalIntegrable F volume 0 t) :
    blockTwo j (duhamel F t) = duhamel (fun τ ↦ blockTwo j (F τ)) t := by
  have hint := duhamel_integrable hF
  simp_rw [wave_zero_data_left] at hint
  simp only [duhamel,blockTwo_eq,blockTwoCLM,
    fourierMultiplierCLM_waveDuhamelSolution _ _ _ hint,map_zero]

theorem blockTwo_duhamel_ae (j : ℕ) (hF : Integrable F forwardTime) :
    (fun t ↦ blockTwo j (duhamel F t)) =ᵐ[forwardTime] duhamel (fun τ ↦ blockTwo j (F τ)) :=
  ae_restrict_of_forall_mem measurableSet_Ici fun _ ht ↦
    blockTwo_duhamel j (source_interval hF ht)

end Strauss.Ten
