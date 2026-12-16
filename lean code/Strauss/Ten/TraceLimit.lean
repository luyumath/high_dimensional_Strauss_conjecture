module

public import Strauss.Ten.TraceDifference

/-! Convergence in L¹ of time and pointwise at both ends, including the velocity. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ}
variable {F G : ℝ → L2 n} {S : ℕ → ℝ → L2 n}

theorem source_l1_limit (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (hS : ∀ j, IntegrableHs σ (S j) (closedTime 0 T))
    (hL : Tendsto (fun j ↦ (timeHs σ (S j-F) (closedTime 0 T)).toReal) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ t, ‖(S j - F) t‖ ∂closedTime 0 T) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun j ↦ source_l1_bound hσ ((hS j).sub hF)) hL

theorem duhamel_l1_limit (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T))
    (hS : ∀ j, IntegrableHs σ (S j) (closedTime 0 T))
    (hL : Tendsto (fun j ↦ (timeHs σ (S j-F) (closedTime 0 T)).toReal) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ t, ‖(duhamel (S j) - duhamel F) t‖ ∂closedTime 0 T)
      atTop (𝓝 0) := by
  have h := (hL.const_mul (gainBound T + 1)).const_mul T
  rw [mul_zero,mul_zero] at h
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun j ↦ trace_l1_difference hσ hT (hS j) hF) h

theorem trace_limit (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (hS : ∀ j, IntegrableHs σ (S j) (closedTime 0 T))
    (hL : Tendsto (fun j ↦ (timeHs σ (S j-F) (closedTime 0 T)).toReal) atTop (𝓝 0))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun j ↦ duhamel (S j) t) atTop (𝓝 (duhamel F t)) ∧
    Tendsto (fun j ↦ duhamelVelocity (S j) t) atTop (𝓝 (duhamelVelocity F t)) := by
  have h := hL.const_mul (gainBound T + 1)
  rw [mul_zero] at h
  have hdiff := fun j ↦ trace_difference hσ (hS j) hF ht
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  · exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (hdiff j)) h
  · exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun j ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (hdiff j)) h

end Strauss.Ten
