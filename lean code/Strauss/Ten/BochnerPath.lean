module

public import Strauss.Ten.WeakIdentity

/-! Isometric realization of the time Besov norms by actual Bochner classes. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ : ℝ} {a r : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ a)]
  {μ : Measure ℝ} {v : ℝ → SpatialLp n r} {U : ℝ → L2 n}

theorem bochner_represents (hs : 0 < σ) (hr : r ≠ ⊤)
    (hv : MemTimeBesov σ hr v a μ) (he : Represents μ v U) :
    ∃ z : Lp (StrongBesov n hs hr) a μ,
      Represents μ (strongDown hs hr n ∘ ⇑z) U ∧
      ENNReal.ofReal ‖z‖ = waveBesov U σ a r μ := by
  obtain ⟨hw,hsw,hn⟩ := timeBesov_strong hs hr (zero_lt_one.trans_le Fact.out).ne' hv
  refine ⟨hw.toLp _,?_,?_⟩
  · filter_upwards [hw.coeFn_toLp,hsw,he] with t ht ht' ht''
    rw [Function.comp_apply] at ht'
    rw [Function.comp_apply,ht,ht']
    exact ht''
  rw [ofReal_norm,Lp.eNorm_def,eLpNorm_congr_ae hw.coeFn_toLp,← hn]
  exact represents_timeBesov he _ _ _

end Strauss.Ten
