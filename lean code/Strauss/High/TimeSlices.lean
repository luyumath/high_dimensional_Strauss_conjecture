module

public import Strauss.High.CompactSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A time primitive on the compact ball is carried to Lp by a fixed bounded linear map. -/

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

theorem scalar_time_formula (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t)
    (x : Space n) : w (t,x) = w (0,x) + ∫ s in (0 : ℝ)..t, forwardD (1,0) w (s,x) := by
  have hc : ContinuousOn (fun s => forwardD (1,0) w (s,x)) time :=
    (forwardD_continuous hw (1,0)).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hs => hs)
  exact (Weak.time_derivative_iff_integral (u := fun s => w (s,x)) hc).mp
    (fun _ hs => time_hasDerivWithin hw hs x) t ht

theorem compact_time_formula (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t)
    (K : TopologicalSpace.Compacts (Space n)) (a b : ℝ → (K →ᵇ ℝ))
    (ha : ∀ s ≥ 0, ∀ x : K, a s x = w (s,x)) (hb : Continuous b)
    (he : ∀ s ≥ 0, ∀ x : K, b s x = forwardD (1,0) w (s,x)) :
    a t = a 0 + ∫ s in (0 : ℝ)..t, b s := by
  ext x
  let E : (K →ᵇ ℝ) →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ x
  have hE : (∫ s in (0 : ℝ)..t, forwardD (1,0) w (s,x)) = E (∫ s in (0 : ℝ)..t, b s) := by
    rw [← E.intervalIntegral_comp_comm (hb.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht]
    exact fun s hs => (he s hs.1 x).symm
  change a t x = a 0 x + E (∫ s in (0 : ℝ)..t, b s)
  rw [ha t ht, ha 0 le_rfl, ← hE]
  exact scalar_time_formula hw ht x

theorem IsSupersolution.time_formula [Fact (1 ≤ ENNReal.ofReal d)]
    (hw : IsSupersolution p r w) (ht : 0 ≤ t) :
    sliceLp d w t = sliceLp d w 0 +
      ∫ s in (0 : ℝ)..t, sliceLp d (forwardD (1,0) w) s := by
  let K : TopologicalSpace.Compacts (Space n) := ⟨closedBall 0 (t+r), isCompact_closedBall _ _⟩
  let : IsFiniteMeasure (volume.restrict (K : Set (Space n))) :=
    isFiniteMeasure_restrict.mpr K.isCompact.measure_lt_top.ne
  let R : (K →ᵇ ℝ) →L[ℝ] Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n)) :=
    subtypeToLp K.isCompact.isClosed.measurableSet
  have hc : ContDiffOn ℝ 1 w (forwardDomain n) := hw.regular.of_le (by norm_num)
  have hd := forwardD_continuous hc (1,0)
  obtain ⟨a,_,ha⟩ := continuous_lift K hc.continuousOn
  obtain ⟨b,hb,he⟩ := continuous_lift K hd
  have hK (s : ℝ) (hs : s ≤ t) : closedBall (0 : Space n) (s+r) ⊆ K :=
    closedBall_subset_closedBall (add_le_add_left hs r)
  have ha' (s : ℝ) (hz : 0 ≤ s) (hs : s ≤ t) : R (a s) = sliceLp d w s :=
    lift_slice K hc.continuousOn hw.cone hz (hK s hs) (a s) (ha s hz)
  have hi : (∫ s in (0 : ℝ)..t, sliceLp d (forwardD (1,0) w) s) =
      R (∫ s in (0 : ℝ)..t, b s) := by
    rw [← R.intervalIntegral_comp_comm (hb.intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le ht]
    exact fun s hs => (lift_slice K hd (forwardD_cone hw.cone (1,0))
      hs.1 (hK s hs.2) (b s) (he s hs.1)).symm
  rw [hi, ← ha' t ht le_rfl, ← ha' 0 le_rfl ht,
    compact_time_formula hc ht K a b ha hb he, map_add]

end Strauss.High.Grid
end
