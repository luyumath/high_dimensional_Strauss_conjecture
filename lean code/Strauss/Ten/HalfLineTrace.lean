module

public import Strauss.Ten.VelocitySign

/-! Recover the closed half-line trace at every time from the finite closed intervals. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ : ℝ} {U V : ℝ → L2 n}

theorem halfLineTrace (h : ∀ T > 0, HasTimeTrace σ U V (Icc 0 T)) :
    HasTimeTrace σ U V (Ici 0) := by
  have ha {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) := h (t+1) (lt_of_le_of_lt ht (lt_add_one t))
  have hb {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : t ∈ Icc (0 : ℝ) (t+1) := ⟨ht,(lt_add_one t).le⟩
  have hn (t : ℝ) : Icc 0 (t+1) ∈ 𝓝[Ici 0] t :=
    inter_mem_nhdsWithin (Ici 0) (Iic_mem_nhds (lt_add_one t))
  exact ⟨fun t ht ↦ (ha ht).high t (hb ht), fun t ht ↦ (ha ht).low t (hb ht),
    fun t ht ↦ (ha ht).velocity t (hb ht),
    fun t ht ↦ ((ha ht).continuous_high t (hb ht)).mono_of_mem_nhdsWithin (hn t),
    fun t ht ↦ ((ha ht).continuous_velocity t (hb ht)).mono_of_mem_nhdsWithin (hn t),
    fun t ht ↦ ((ha ht).derivative t (hb ht)).mono_of_mem_nhdsWithin (hn t)⟩

end Strauss.Ten
