module

public import Strauss.Ten.BlockValue

/-! Strong measurability in Besov coordinates by finite padding and almost everywhere convergence. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ} (hs : 0 < σ) (hr : r ≠ ⊤)
  {μ : Measure ℝ} {v : ℝ → SpatialLp n r}

def strongValue (f : SpatialLp n r) : StrongBesov n hs hr :=
  if hf : lpBesov σ hr f < ⊤ then toStrong hs hr f hf else 0

theorem strongValue_eq (f : SpatialLp n r) (hf : lpBesov σ hr f < ⊤) :
    strongValue hs hr f = toStrong hs hr f hf := by
  rw [strongValue,dite_eq_left hf]

theorem strongValue_top (f : SpatialLp n r) (hf : lpBesov σ hr f = ⊤) :
    strongValue hs hr f = 0 := by
  rw [strongValue,dite_eq_right (not_lt.mpr hf.ge)]

theorem strongValue_recover (ha : ∀ᵐ t ∂μ, lpBesov σ hr (v t) < ⊤) :
    strongDown hs hr n ∘ (strongValue hs hr ∘ v) =ᵐ[μ] v := by
  filter_upwards [ha] with t ht
  simp only [Function.comp_apply,strongValue_eq hs hr _ ht,strongDown_toStrong]

theorem paddedBlocks_ae (ha : ∀ᵐ t ∂μ, lpBesov σ hr (v t) < ⊤) :
    ∀ᵐ t ∂μ, Tendsto (fun N ↦ paddedBlocks σ hr N (v t)) atTop
      (𝓝 (blockInclusion hs hr n (strongValue hs hr (v t)))) := by
  filter_upwards [ha] with t ht
  rw [strongValue_eq hs hr _ ht]
  exact paddedBlocks_tendsto σ hr _ ht

theorem strongValue_meas (hv : AEStronglyMeasurable v μ)
    (ha : ∀ᵐ t ∂μ, lpBesov σ hr (v t) < ⊤) :
    AEStronglyMeasurable (strongValue hs hr ∘ v) μ := by
  apply (blockInclusion_isometry hs hr n).isEmbedding.aestronglyMeasurable_comp_iff.mp
  exact aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (paddedBlocks σ hr N).continuous.comp_aestronglyMeasurable hv)
    (paddedBlocks_ae hs hr ha)

end Strauss.Ten
