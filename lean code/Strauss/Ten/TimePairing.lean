module

public import Strauss.Ten.WaveGreen
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Holder

/-! Continuity of the pairing with a time-dependent L² test on a compact interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t a b T σ : ℝ} {J : Set ℝ}
variable {U V A F P Q R B : ℝ → L2 n}

theorem continuousOn_mem_top (hp : ContinuousOn P (Icc a b)) :
    MemLp P ⊤ (closedTime a b) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  exact memLp_top_of_bound (hp.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

theorem time_inner_integrable (hp : ContinuousOn P (Icc a b))
    (hf : Integrable F (closedTime a b)) :
    Integrable (fun t ↦ inner ℂ (P t) (F t)) (closedTime a b) :=
  (continuousOn_mem_top hp).integrable_inner_of_holderConjugate
    (memLp_one_iff_integrable.mpr hf)

theorem time_inner_bound (hf : Integrable F (closedTime a b)) {C : ℝ}
    (hC : ∀ t ∈ Icc a b, ‖P t‖ ≤ C) :
    ‖∫ t, inner ℂ (P t) (F t) ∂closedTime a b‖ ≤ C * ∫ t, ‖F t‖ ∂closedTime a b := by
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le (hf.norm.const_mul C)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hC t ht) (norm_nonneg _)))

theorem time_inner_tendsto {G : ℕ → ℝ → L2 n} (hp : ContinuousOn P (Icc a b))
    (hg : ∀ j, Integrable (G j) (closedTime a b)) (hf : Integrable F (closedTime a b))
    (hlim : Tendsto (fun j ↦ ∫ t, ‖(G j - F) t‖ ∂closedTime a b) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ t, inner ℂ (P t) (G j t) ∂closedTime a b) atTop
      (𝓝 (∫ t, inner ℂ (P t) (F t) ∂closedTime a b)) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have h := hlim.const_mul C
  rw [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun j ↦ norm_nonneg _) (fun j ↦ ?_) h
  rw [← integral_sub (time_inner_integrable hp (hg j)) (time_inner_integrable hp hf)]
  simpa only [Pi.sub_apply,inner_sub_right] using time_inner_bound ((hg j).sub hf) hC

end Strauss.Ten
