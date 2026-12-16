module

public import Strauss.Ten.BlockRange

/-! Exact conversion between weighted block coordinates and their spatial representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ} (hs : 0 < σ) (hr : r ≠ ⊤)

def strongDown (n : ℕ) : StrongBesov n hs hr →L[ℂ] SpatialLp n r :=
  (synthesize hs).comp (blockRange n hs hr).subtypeL

theorem strongDown_le (z : StrongBesov n hs hr) :
    ‖strongDown hs hr n z‖ ≤ embedConst σ * ‖z‖ := norm_synthesize_le hs z.val

theorem blockInclusion_isometry (n : ℕ) : Isometry (blockInclusion hs hr n) :=
  (blockInclusion hs hr n).isometry

theorem strongDown_blocks (z : StrongBesov n hs hr) :
    weightedFamily σ (fun j ↦ blockLp hr j (strongDown hs hr n z)) = ⇑z.val :=
  funext fun j ↦ (z.property j).symm

theorem strongDown_mem (z : StrongBesov n hs hr) : lpBesov σ hr (strongDown hs hr n z) < ⊤ := by
  rw [← mem_square_blocks,strongDown_blocks]
  exact z.val.property

theorem strongDown_series (z : StrongBesov n hs hr) :
    blockSeries σ hr (strongDown hs hr n z) (strongDown_mem hs hr z) = z.val :=
  lp.ext (strongDown_blocks hs hr z)

theorem strongDown_enorm (z : StrongBesov n hs hr) :
    lpBesov σ hr (strongDown hs hr n z) = ‖z‖ₑ := by
  rw [← blockSeries_enorm σ hr _ (strongDown_mem hs hr z), strongDown_series]
  rfl

theorem strongDown_injective (n : ℕ) : Function.Injective (strongDown hs hr n) := by
  intro z w h
  apply Subtype.ext
  apply lp.ext
  rw [← strongDown_blocks hs hr z,← strongDown_blocks hs hr w,h]

def toStrong (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) : StrongBesov n hs hr :=
  ⟨blockSeries σ hr f hf,blockSeries_mem hs hr f hf⟩

theorem strongDown_toStrong (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    strongDown hs hr n (toStrong hs hr f hf) = f :=
  synthesize_blockSeries σ hr hs f hf

theorem toStrong_enorm (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    ‖toStrong hs hr f hf‖ₑ = lpBesov σ hr f := blockSeries_enorm σ hr f hf

theorem toStrong_strongDown (z : StrongBesov n hs hr) :
    toStrong hs hr (strongDown hs hr n z) (strongDown_mem hs hr z) = z :=
  Subtype.ext (strongDown_series hs hr z)

end Strauss.Ten
