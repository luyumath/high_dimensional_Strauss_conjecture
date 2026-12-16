module

public import Strauss.High.SupportComparison
public import PDE.Analysis.Calculus.CompactLpCurry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Time slices of a continuous field supported in the forward cone. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}

/-- Only the values at nonnegative times enter the iteration. -/
def sliceLp (d : ℝ) (w : ℝ × Space n → ℝ) (t : ℝ) :
    Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n)) := by
  classical
  exact if h : MemLp (fun x => w (t,x)) (ENNReal.ofReal d) volume then
    h.toLp (fun x => w (t,x)) else 0

theorem sliceLp_ae (hc : ContinuousOn w (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → w (t,x) = 0) (ht : 0 ≤ t) (d : ℝ) :
    ⇑(sliceLp d w t) =ᵐ[volume] fun x => w (t,x) := by
  have h : MemLp (fun x => w (t,x)) (ENNReal.ofReal d) volume :=
    (slice_cont hc ht).memLp_of_hasCompactSupport (slice_support hs ht)
  rw [sliceLp, dite_eq_left h]
  exact h.coeFn_toLp

theorem forwardD_cone (hs : ∀ s ≥ 0, ∀ x, s+r < ‖x‖ → w (s,x) = 0)
    (v : ℝ × Space n) (t : ℝ) (ht : 0 ≤ t) (x : Space n) (hx : t+r < ‖x‖) :
    forwardD v w (t,x) = 0 := by
  have ho : IsOpen {y : ℝ × Space n | y.1+r < ‖y.2‖} :=
    isOpen_lt (continuous_fst.add continuous_const) continuous_snd.norm
  have hz : w =ᶠ[𝓝[forwardDomain n] (t,x)] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (show (t,x) ∈ _ from hx)),
      self_mem_nhdsWithin] with y hy hy'
    exact hs y.1 hy' y.2 hy
  exact (forwardD_germ_zero v hz).self_of_nhdsWithin ht

theorem sliceLp_continuousOn [Fact (1 ≤ ENNReal.ofReal d)]
    (hc : ContinuousOn w (forwardDomain n))
    (hs : ∀ t ≥ 0, ∀ x, t+r < ‖x‖ → w (t,x) = 0) (T : ℝ) :
    ContinuousOn (sliceLp d w) (Icc 0 T) := by
  let K : TopologicalSpace.Compacts (Space n) := ⟨closedBall 0 (T+r), isCompact_closedBall _ _⟩
  let : IsFiniteMeasure (volume.restrict (K : Set (Space n))) :=
    isFiniteMeasure_restrict.mpr K.isCompact.measure_lt_top.ne
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_Lp_of_common_compact_support K (f := fun t : Icc 0 T => fun x => w (t,x))
  · exact hc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd) fun z => z.1.2.1
  · intro t x hx
    apply hs _ t.2.1
    refine lt_of_not_ge fun h => hx ?_
    exact mem_closedBall.mpr ((dist_zero_right x).trans_le
      (h.trans (add_le_add_left t.2.2 r)))
  · exact fun t => sliceLp_ae hc hs t.2.1 d

theorem IsSupersolution.value_curve [Fact (1 ≤ ENNReal.ofReal d)]
    (hw : IsSupersolution p r w) (T : ℝ) :
    ContinuousOn (sliceLp d w) (Icc 0 T) :=
  sliceLp_continuousOn hw.regular.continuousOn hw.cone T

theorem IsSupersolution.derivative_curve [Fact (1 ≤ ENNReal.ofReal d)]
    (hw : IsSupersolution p r w) (v : ℝ × Space n) (T : ℝ) :
    ContinuousOn (sliceLp d (forwardD v w)) (Icc 0 T) :=
  sliceLp_continuousOn (forwardD_c1 hw.regular v).continuousOn (forwardD_cone hw.cone v) T

end Strauss.High.Grid
end
