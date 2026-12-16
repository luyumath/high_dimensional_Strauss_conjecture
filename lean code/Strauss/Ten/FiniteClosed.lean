module

public import Strauss.Ten.MonotoneTime

/-! First pass to the limit at fixed N, then let N tend to infinity as in 5.A10 (1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (σ : ℝ) (hr : r ≠ ⊤) {a : ℝ≥0∞} {μ : Measure ℝ} [Fact (1 ≤ a)]

variable {u : ℕ → Lp (SpatialLp n r) a μ} {v : Lp (SpatialLp n r) a μ} {M : ℝ≥0∞}

theorem finiteTime_tendsto (N : ℕ) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun j ↦ ‖finiteTime σ hr N (u j)‖) atTop (𝓝 ‖finiteTime σ hr N v‖) :=
  (((continuous_finiteTime (n := n) (a := a) (μ := μ) σ hr N).tendsto v).comp hu).norm

theorem finiteTime_limit_le (N : ℕ) (hu : Tendsto u atTop (𝓝 v))
    (hb : ∀ j, timeBesov σ hr (u j) a μ ≤ M) :
    ‖finiteTime σ hr N v‖ₑ ≤ M := by
  have h := (((continuous_finiteTime (n := n) (a := a) (μ := μ) σ hr N).tendsto v).comp hu).eNorm
  exact le_of_tendsto h (.of_forall fun j ↦ (finiteTime_le_full σ hr N (u j)).trans (hb j))

theorem timeBesov_limit_le (ht : a ≠ ⊤) (hu : Tendsto u atTop (𝓝 v))
    (hb : ∀ j, timeBesov σ hr (u j) a μ ≤ M) :
    timeBesov σ hr v a μ ≤ M :=
  timeBesov_le_of_finiteTime σ hr (zero_lt_one.trans_le Fact.out).ne' ht
    (fun N ↦ finiteTime_limit_le σ hr N hu hb)

theorem isClosed_timeBesov_le (ht : a ≠ ⊤) (M : ℝ≥0∞) :
    IsClosed {v : Lp (SpatialLp n r) a μ | timeBesov σ hr v a μ ≤ M} :=
  isSeqClosed_iff_isClosed.mp fun _ _ hu h ↦ timeBesov_limit_le σ hr ht h hu

theorem timeBesov_limit_ae (ht : a ≠ ⊤) (hM : M ≠ ⊤) (hu : Tendsto u atTop (𝓝 v))
    (hb : ∀ j, timeBesov σ hr (u j) a μ ≤ M) :
    ∀ᵐ t ∂μ, lpBesov σ hr (v t) < ⊤ :=
  timeBesov_ae_lt_top (zero_lt_one.trans_le Fact.out).ne'
    (ne_top_of_le_ne_top hM (timeBesov_limit_le σ hr ht hu hb))

end Strauss.Ten
