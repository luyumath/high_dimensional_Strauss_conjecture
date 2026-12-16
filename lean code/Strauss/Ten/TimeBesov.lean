module

public import Strauss.Ten.FieldBlock
public import Strauss.Ten.BesovCut

/-! The time norm of the manuscript's Besov blocks on spatial Lʳ representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {r a : ℝ≥0∞} [Fact (1 ≤ r)] {μ ν : Measure ℝ}
  {v w : ℝ → SpatialLp n r} {hr : r ≠ ⊤}

def timeBesov (σ : ℝ) (hr : r ≠ ⊤) (v : ℝ → SpatialLp n r) (a : ℝ≥0∞) (μ : Measure ℝ) :=
  eLpNorm (fun t ↦ lpBesov σ hr (v t)) a μ

def MemTimeBesov (σ : ℝ) (hr : r ≠ ⊤) (v : ℝ → SpatialLp n r) (a : ℝ≥0∞) (μ : Measure ℝ) : Prop :=
  AEStronglyMeasurable v μ ∧ timeBesov σ hr v a μ ≠ ⊤

theorem aemeasurable_lpBesov (σ : ℝ) (hr : r ≠ ⊤) (hv : AEStronglyMeasurable v μ) :
    AEMeasurable (fun t ↦ lpBesov σ hr (v t)) μ :=
  aemeasurable_lqNorm_comp
    (g := fun j t ↦ ENNReal.ofReal (dyadic σ j) * ‖blockLp hr j (v t)‖ₑ)
    (fun j ↦ aemeasurable_const.mul ((blockLp hr j).continuous.comp_aestronglyMeasurable hv).eNorm) 2

theorem timeBesov_congr (h : v =ᵐ[μ] w) (σ : ℝ) (hr : r ≠ ⊤) (a : ℝ≥0∞) :
    timeBesov σ hr v a μ = timeBesov σ hr w a μ :=
  eLpNorm_congr_ae (h.mono fun _ he ↦ congrArg (lpBesov σ hr) he)

theorem timeBesov_ae_lt_top (ha : a ≠ 0) (hv : timeBesov σ hr v a μ ≠ ⊤) :
    ∀ᵐ t ∂μ, lpBesov σ hr (v t) < ⊤ := TauCeti.ae_lt_top_of_eLpNorm_ne_top ha hv

theorem timeBesov_mono (hle : μ ≤ ν) (σ : ℝ) (hr : r ≠ ⊤) (v : ℝ → SpatialLp n r) (a : ℝ≥0∞) :
    timeBesov σ hr v a μ ≤ timeBesov σ hr v a ν := eLpNorm_mono_measure _ hle

theorem memTimeBesov_mono (h : MemTimeBesov σ hr v a ν) (hle : μ ≤ ν) :
    MemTimeBesov σ hr v a μ :=
  ⟨h.1.mono_measure hle,ne_top_of_le_ne_top h.2 (timeBesov_mono hle _ _ _ _)⟩

theorem timeBesov_add (σ : ℝ) (hr : r ≠ ⊤) (ha : 1 ≤ a)
    (hv : AEStronglyMeasurable v μ) (hw : AEStronglyMeasurable w μ) :
    timeBesov σ hr (v+w) a μ ≤ timeBesov σ hr v a μ + timeBesov σ hr w a μ := by
  refine le_trans ?_ (eLpNorm_add_le (f := fun t ↦ lpBesov σ hr (v t))
    (g := fun t ↦ lpBesov σ hr (w t)) ha)
  refine eLpNorm_mono_eNorm_ae (aemeasurable_lpBesov σ hr (hv.add hw)).aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  simpa only [Pi.add_apply,eNorm_eq_self] using lpBesov_add_le σ hr (v t) (w t)

theorem timeBesov_embed (n : ℕ) (hr : r ≠ ⊤) (hs : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure ℝ) (a : ℝ≥0∞), 0 < a → ∀ v : ℝ → SpatialLp n r,
      AEStronglyMeasurable v μ → eLpNorm v a μ ≤ ENNReal.ofReal C * timeBesov σ hr v a μ := by
  obtain ⟨C,hC,h⟩ := lpBesov_base n hr hs
  refine ⟨C,hC,fun μ a ha v hv ↦ ?_⟩
  rw [timeBesov,← eLpNorm_const_mul_ennreal_of_pos ha]
  refine eLpNorm_mono_eNorm_ae hv (.of_forall fun t ↦ ?_)
  simpa only [eNorm_eq_self] using h (v t)

theorem memLp_of_timeBesov (hs : 0 < σ) (ha : 0 < a) (hv : MemTimeBesov σ hr v a μ) :
    MemLp v a μ := by
  obtain ⟨_,_,h⟩ := timeBesov_embed n hr hs
  exact (h μ a ha v hv.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_top_iff_ne_top.mpr hv.2))

end Strauss.Ten
