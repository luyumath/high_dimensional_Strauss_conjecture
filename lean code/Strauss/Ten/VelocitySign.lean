module

public import Strauss.Ten.JoinCurve

/-! Signs of the real velocity and its Sobolev coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ : ℝ} {v : L2 n}

theorem memHs_neg (hv : MemHs σ v) : MemHs σ (-v) := by
  simpa using memHs_real_smul hv (-1)

theorem AEReal_neg (hv : AEReal (⇑v)) : AEReal (⇑(-v)) := by
  simpa using AEReal_smul hv (-1)

theorem hsValue_neg (hv : MemHs σ v) : hsValue σ (-v) = -hsValue σ v := by
  have hz : MemHs σ (0 : L2 n) := by simpa using memHs_sub hv hv
  have he : hsValue σ (0 : L2 n) = 0 := by simpa using hsValue_sub hv hv
  simpa only [he, zero_sub] using hsValue_sub hz hv

end Strauss.Ten
