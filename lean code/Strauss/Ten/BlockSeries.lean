module

public import Strauss.Ten.PaddedBlocks
public import Strauss.Ten.LpRebuild

/-! Weighted coordinates of an actual spatial Besov element and reconstruction in Lʳ. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤)

theorem mem_square_blocks (f : SpatialLp n r) :
    Memℓp (weightedFamily σ (fun j ↦ blockLp hr j f)) 2 ↔ lpBesov σ hr f < ⊤ :=
  (memBesov_iff_of_blocks (fun j ↦ distribBlock_lp hr j f)).symm.trans
    (memBesov_lp_iff_norm σ hr f)

def blockSeries (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) : SquareFamily (SpatialLp n r) :=
  ⟨_,(mem_square_blocks σ hr f).mpr hf⟩

theorem blockSeries_apply (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) (j : ℕ) :
    blockSeries σ hr f hf j = (dyadic σ j : ℂ) • blockLp hr j f := rfl

theorem blockSeries_enorm (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    ‖blockSeries σ hr f hf‖ₑ = lpBesov σ hr f := by
  rw [← ofReal_norm]
  exact (eFreqNorm_of_mem ((mem_square_blocks σ hr f).mpr hf)).symm

theorem paddedBlocks_tendsto (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    Tendsto (fun N ↦ paddedBlocks σ hr N f) atTop (𝓝 (blockSeries σ hr f hf)) := by
  simp_rw [paddedBlocks_apply]
  exact (tendsto_add_atTop_iff_nat 1).mpr
    (lp.hasSum_single ENNReal.ofNat_ne_top (blockSeries σ hr f hf)).tendsto_sum_nat

theorem synthesize_blockSeries (hs : 0 < σ) (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    synthesize hs (blockSeries σ hr f hf) = f := by
  have h := tendsto_unweight hs (blockSeries σ hr f hf)
  have he : unweight σ (blockSeries σ hr f hf) = fun j ↦ blockLp hr j f :=
    unweight_weightedFamily ((mem_square_blocks σ hr f).mpr hf)
  rw [he] at h
  exact tendsto_nhds_unique h (tendsto_sum_blockLp hr f)

end Strauss.Ten
