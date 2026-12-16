module

public import Strauss.Ten.TimeBesov

/-! Spatial representatives of the linear estimates, with equality in both time norms. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {σ : ℝ} {r a : ℝ≥0∞} [Fact (1 ≤ r)] {μ : Measure ℝ}
  {U : ℝ → L2 n} {v : ℝ → SpatialLp n r}

theorem represents_timeBesov (h : Represents μ v U) (σ : ℝ) (hr : r ≠ ⊤) (a : ℝ≥0∞) :
    timeBesov σ hr v a μ = waveBesov U σ a r μ :=
  eLpNorm_congr_ae (h.mono fun _ ht ↦ (fieldBesov_eq hr σ ht).symm)

theorem waveCast_represents (hs : 0 < σ) (ha : a ≠ 0) (h : waveBesov U σ a r μ ≠ ⊤) :
    Represents μ (waveCast r U) U :=
  (TauCeti.ae_lt_top_of_eLpNorm_ne_top ha h).mono fun _ ht ↦
    spatialValue_ae (fieldBesov_memLp hs ht)

theorem waveCast_besov (hs : 0 < σ) (hr : r ≠ ⊤) (ha : 0 < a)
    (hU : AEStronglyMeasurable U μ) (h : waveBesov U σ a r μ ≠ ⊤) :
    Represents μ (waveCast r U) U ∧ MemTimeBesov σ hr (waveCast r U) a μ ∧
    MemLp (waveCast r U) a μ ∧ timeBesov σ hr (waveCast r U) a μ = waveBesov U σ a r μ := by
  have he := waveCast_represents hs ha.ne' h
  have hn := represents_timeBesov he σ hr a
  have hm : MemTimeBesov σ hr (waveCast r U) a μ :=
    ⟨waveCast_meas hr hU,hn.trans_ne h⟩
  exact ⟨he,hm,memLp_of_timeBesov hs ha hm,hn⟩

end Strauss.Ten
