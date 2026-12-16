module

public import Strauss.Ten.BlockSeries

/-! The closed subspace of weighted block sequences recovered from their Lʳ sum. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ} (hs : 0 < σ) (hr : r ≠ ⊤)

set_option maxHeartbeats 640000 in
def blockRange (n : ℕ) (hs : 0 < σ) (hr : r ≠ ⊤) :
    Submodule ℂ (SquareFamily (SpatialLp n r)) where
  carrier := {z | ∀ j, z j = (dyadic σ j : ℂ) • blockLp hr j (synthesize hs z)}
  zero_mem' := by
    intro j
    simp only [lp.coeFn_zero,Pi.zero_apply,map_zero,smul_zero]
  add_mem' := by
    intro z w hz hw j
    rw [lp.coeFn_add,Pi.add_apply,hz j,hw j,map_add,map_add,smul_add]
  smul_mem' := by
    intro c z hz j
    rw [lp.coeFn_smul,Pi.smul_apply,hz j,map_smul,map_smul]
    exact smul_comm c (dyadic σ j : ℂ) _

theorem blockSeries_mem (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    blockSeries σ hr f hf ∈ blockRange n hs hr := by
  intro j
  rw [synthesize_blockSeries,blockSeries_apply]

theorem blockRange_closed (n : ℕ) : IsClosed (blockRange n hs hr : Set (SquareFamily (SpatialLp n r))) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  intro u z hu hz j
  have hrec := ((synthesize hs).continuous.tendsto z).comp hz
  have hblock := (((blockLp hr j).continuous.tendsto _).comp hrec).const_smul (dyadic σ j : ℂ)
  have heval := ((lp.evalCLM ℂ (fun _ : ℕ ↦ SpatialLp n r) 2 j).continuous.tendsto z).comp hz
  exact tendsto_nhds_unique (heval.congr (fun i ↦ hu i j)) hblock

abbrev StrongBesov (n : ℕ) (hs : 0 < σ) (hr : r ≠ ⊤) := ↥(blockRange n hs hr)

instance completeStrongBesov : CompleteSpace (StrongBesov n hs hr) :=
  (blockRange_closed hs hr n).completeSpace_coe

def blockInclusion (n : ℕ) : StrongBesov n hs hr →ₗᵢ[ℂ] SquareFamily (SpatialLp n r) :=
  (blockRange n hs hr).subtypeₗᵢ

theorem blockInclusion_apply (z : StrongBesov n hs hr) (j : ℕ) :
    blockInclusion hs hr n z j = (dyadic σ j : ℂ) • blockLp hr j (synthesize hs z.val) :=
  z.property j

end Strauss.Ten
