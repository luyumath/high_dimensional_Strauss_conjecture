module

public import Strauss.High.WeightedTrace
public import Strauss.High.WeakTimeLimit
public import Strauss.High.WeakSpaceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Distributional spatial derivatives and the time primitive for the same limits. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {W w w₀ : ℝ × Space n → ℝ} {K : Set (ℝ × Space n)} {h : SpacetimeTest n}
variable {hp : 1 < p} {a b θ : ℝ} {j : ℕ}
variable {T : ℝ} (s : WeightedCorrectionSequence p hp W r σ c C w₀)
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}

theorem IsWeightedSupersolution.spatial_pairing (hw : IsWeightedSupersolution p r W w)
    (ht : 0 ≤ t) (i : Fin n) (φ : SpatialTest n) :
    (∫ x, w (t,x) * Weak.spatialDeriv i φ x) =
      -(∫ x, forwardD (coordinateVector i.succ) w (t,x) * φ x) := by
  have hc : ContDiffOn ℝ 1 w (forwardDomain n) := hw.regular.of_le (by norm_num)
  have hk : HasCompactSupport (fun x => w (t,x)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space n) (t+r)) ?_
    intro x hx
    rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (hw.cone _ ht x h)
  have h := PDE.Analysis.integral_mul_fderiv_eq_neg (μ := volume)
    (EuclideanSpace.single i 1) (slice_contDiff hc ht) (φ.contDiff.of_le (by simp)) hk
  simp only [Weak.spatialDeriv_apply, slice_fderiv hc ht] at h ⊢
  exact h

theorem WeightedCorrectionSequence.spatial_at (ht : 0 ≤ t) (i : Fin n) (j : ℕ) (d : ℝ) :
    Weak.HasSpatialDerivative i (sliceLp d (s.value j) t)
      (sliceLp d (forwardD (coordinateVector i.succ) (s.value j)) t) := by
  intro φ
  have hleft := integral_congr_ae ((s.value_ae ht d j).mul
    (EventuallyEq.rfl (f := ⇑(Weak.spatialDeriv i φ))))
  have hright := integral_congr_ae ((s.derivative_ae (coordinateVector i.succ) ht d j).mul
    (EventuallyEq.rfl (f := ⇑φ)))
  exact hleft.trans (((s.valid j).upper.spatial_pairing ht i φ).trans
    (congrArg Neg.neg hright.symm))

theorem WeightedCorrectionSequence.limit_spatial [Fact (1 ≤ ENNReal.ofReal (q p hp))]
    {u v : Lp ℝ (ENNReal.ofReal (q p hp)) (volume : Measure (Space n))}
    (ht : 0 ≤ t) (i : Fin n)
    (hu : Tendsto (fun j => sliceLp (q p hp) (s.value j) t) atTop (𝓝 u))
    (hv : Tendsto
      (fun j => sliceLp (q p hp) (forwardD (coordinateVector i.succ) (s.value j)) t)
      atTop (𝓝 v)) : Weak.HasSpatialDerivative i u v :=
  Weak.HasSpatialDerivative.of_tendsto (q_bounds hp).1.le i
    (fun j => s.spatial_at ht i j (q p hp)) hu hv

open BoundedContinuousFunction in
theorem IsWeightedSupersolution.time_formula [Fact (1 ≤ ENNReal.ofReal d)]
    (hw : IsWeightedSupersolution p r W w) (ht : 0 ≤ t) :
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

theorem WeightedCorrectionSequence.limit_integral [Fact (1 ≤ ENNReal.ofReal d)]
    {u v : ℝ → Lp ℝ (ENNReal.ofReal d) (volume : Measure (Space n))}
    (ht : 0 ≤ t) (hv : ContinuousOn v time)
    (hu : TendstoUniformlyOn (fun j => sliceLp d (s.value j)) u atTop (Icc 0 t))
    (hD : TendstoUniformlyOn
      (fun j => sliceLp d (forwardD (coordinateVector 0) (s.value j))) v atTop (Icc 0 t)) :
    u t = u 0 + ∫ x in (0 : ℝ)..t, v x := by
  have hI := primitive_uniform ht
    (fun j => (s.valid j).upper.derivative_curve (d := d) (coordinateVector 0) t)
    (hv.mono Icc_subset_Ici_self) hD
  have ht' : t ∈ Icc 0 t := ⟨ht,le_rfl⟩
  have hz : (0 : ℝ) ∈ Icc 0 t := ⟨le_rfl,ht⟩
  have hlim := (hu.tendsto_at hz).add (hI.tendsto_at ht')
  exact tendsto_nhds_unique (hu.tendsto_at ht')
    (hlim.congr' (Eventually.of_forall fun j =>
      ((s.valid j).upper.time_formula (d := d) ht).symm))

end Strauss.High.Grid
end
