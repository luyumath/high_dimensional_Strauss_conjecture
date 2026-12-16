module

public import Strauss.Ten.HomPartial

/-! Uniform reconstruction on each bounded positive time interval in 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open TauCeti

namespace Strauss.Ten
open Strauss.Free



theorem annularPartial_eq (h k : L2 10) (l : ℕ) (t : ℝ) :
    annularPartial h k l t = wave t (homPartial h l) (homPartial k l) := by
  simp only [annularPartial,annularWave,homPartial,wave_eq_propagators,
    Finset.sum_add_distrib,map_sum]

theorem annularPartial_tendsto (h k : L2 10) (t : ℝ) :
    Tendsto (fun l ↦ annularPartial h k l t) atTop (𝓝 (wave t h k)) := by
  simp_rw [annularPartial_eq,wave_eq_propagators]
  exact (((waveCosPropagator ℂ t).continuous.tendsto h).comp (homPartial_tendsto h)).add
    (((waveSinPropagator ℂ t).continuous.tendsto k).comp (homPartial_tendsto k))

theorem annularPartial_uniform (h k : L2 10) (T : ℝ) :
    TendstoUniformlyOn (annularPartial h k) (fun t ↦ wave t h k) atTop (Set.Icc 0 T) := by
  have hl : Tendsto (fun l ↦ ‖homPartial h l - h‖ + T * ‖homPartial k l - k‖) atTop (𝓝 0) := by
    simpa using ((homPartial_tendsto h).sub_const h).norm.add
      (((homPartial_tendsto k).sub_const k).norm.const_mul T)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hl.eventually (gt_mem_nhds hε)] with l hel t ht
  rw [dist_comm,dist_eq_norm,annularPartial_eq]
  exact (norm_wave_sub_le ht.1 ht.2 _ _ _ _).trans_lt hel

end Strauss.Ten
