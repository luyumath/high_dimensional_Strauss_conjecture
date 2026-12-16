module

public import Strauss.High.WeakSpaceLimit
public import Strauss.Weak.TimeTrace
public import PDE.Analysis.Calculus.CompactCurry
public import PDE.Analysis.MeasureTheory.Lp.ContinuousExtension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fixed time interval the same compact ball carries the field and its time derivative. -/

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

open BoundedContinuousFunction

theorem continuous_lift (K : TopologicalSpace.Compacts (Space n))
    (hc : ContinuousOn w (forwardDomain n)) :
    ∃ a : ℝ → (K →ᵇ ℝ), Continuous a ∧ ∀ s ≥ 0, ∀ x : K, a s x = w (s,x) := by
  let f (s : ℝ) (x : Space n) := w (max s 0,x)
  have hf : Continuous f.uncurry := hc.comp_continuous
    ((continuous_fst.max continuous_const).prodMk continuous_snd) fun z => show 0 ≤ max z.1 0 from le_max_right _ _
  refine ⟨compactCurry K f hf, continuous_compactCurry K f hf, ?_⟩
  intro s hs x
  rw [compactCurry_apply]
  simp only [f, max_eq_left hs]

theorem lift_slice [Fact (1 ≤ ENNReal.ofReal d)]
    (K : TopologicalSpace.Compacts (Space n))
    [IsFiniteMeasure (volume.restrict (K : Set (Space n)))]
    (hc : ContinuousOn w (forwardDomain n))
    (hs : ∀ s ≥ 0, ∀ x, s+r < ‖x‖ → w (s,x) = 0)
    (ht : 0 ≤ t) (hK : closedBall (0 : Space n) (t+r) ⊆ K)
    (a : K →ᵇ ℝ) (ha : ∀ x : K, a x = w (t,x)) :
    subtypeToLp (μ := volume) (p := ENNReal.ofReal d)
      K.isCompact.isClosed.measurableSet a = sliceLp d w t := by
  apply Lp.ext
  filter_upwards [coeFn_subtypeToLp (μ := volume) (p := ENNReal.ofReal d)
    K.isCompact.isClosed.measurableSet a, sliceLp_ae hc hs ht d] with x hx hy
  rw [hx,hy]
  by_cases h : x ∈ K
  · exact (Subtype.coe_injective.extend_apply _ _ (⟨x,h⟩ : K)).trans (ha ⟨x,h⟩)
  · rw [Function.extend_apply' _ _ x (by rintro ⟨y,rfl⟩; exact h y.property)]
    exact (hs t ht x (lt_of_not_ge fun hh => h (hK
      (mem_closedBall.mpr ((dist_zero_right x).trans_le hh))))).symm

end Strauss.High.Grid
end
