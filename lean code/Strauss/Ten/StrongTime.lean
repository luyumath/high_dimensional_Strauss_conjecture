module

public import Strauss.Ten.StrongMeas

/-! The extended time norm is exactly the Bochner Besov norm on all its finite representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ} (hs : 0 < σ) (hr : r ≠ ⊤)
  {a : ℝ≥0∞} {μ : Measure ℝ} {v : ℝ → SpatialLp n r} {w : ℝ → StrongBesov n hs hr}

theorem timeBesov_eq_strong (hw : AEStronglyMeasurable w μ)
    (he : strongDown hs hr n ∘ w =ᵐ[μ] v) :
    timeBesov σ hr v a μ = eLpNorm w a μ := by
  rw [← eLpNorm_eNorm w hw]
  apply eLpNorm_congr_ae
  filter_upwards [he] with t ht
  rw [← ht,Function.comp_apply,strongDown_enorm]

theorem timeBesov_strong (ha : a ≠ 0) (hv : MemTimeBesov σ hr v a μ) :
    MemLp (strongValue hs hr ∘ v) a μ ∧
    strongDown hs hr n ∘ (strongValue hs hr ∘ v) =ᵐ[μ] v ∧
    timeBesov σ hr v a μ = eLpNorm (strongValue hs hr ∘ v) a μ := by
  have hf := timeBesov_ae_lt_top ha hv.2
  have he := strongValue_recover hs hr hf
  have hm := strongValue_meas hs hr hv.1 hf
  have hn := timeBesov_eq_strong hs hr (a := a) hm he
  exact ⟨memLp_iff.mpr (lt_top_iff_ne_top.mpr (hn.symm.trans_ne hv.2)),he,hn⟩

theorem memTimeBesov_of_strong (hw : MemLp w a μ) (he : strongDown hs hr n ∘ w =ᵐ[μ] v) :
    MemTimeBesov σ hr v a μ := by
  have hm := hw.aestronglyMeasurable
  exact ⟨((strongDown hs hr n).continuous.comp_aestronglyMeasurable hm).congr he,
    (timeBesov_eq_strong hs hr hm he).trans_ne hw.eLpNorm_ne_top⟩

theorem memTimeBesov_iff_strong (ha : a ≠ 0) :
    MemTimeBesov σ hr v a μ ↔
      ∃ w : ℝ → StrongBesov n hs hr, MemLp w a μ ∧ strongDown hs hr n ∘ w =ᵐ[μ] v := by
  constructor
  · intro hv
    obtain ⟨hm,he,_⟩ := timeBesov_strong hs hr ha hv
    exact ⟨_,hm,he⟩
  · rintro ⟨_,hw,he⟩
    exact memTimeBesov_of_strong hs hr hw he

theorem strong_path_unique {z : ℝ → StrongBesov n hs hr}
    (he : strongDown hs hr n ∘ w =ᵐ[μ] strongDown hs hr n ∘ z) : w =ᵐ[μ] z :=
  he.mono fun _ ht ↦ strongDown_injective hs hr n ht

end Strauss.Ten
