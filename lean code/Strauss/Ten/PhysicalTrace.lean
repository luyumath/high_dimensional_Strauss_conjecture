module

public import Strauss.Ten.TimeTrace
public import Strauss.Ten.SameCurve

/-! Recover the physical L² trace and its uniqueness, including the velocity at the endpoints. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T τ : ℝ}
variable {F : ℝ → L2 n}

variable {U V W Z : ℝ → L2 n} {J : Set ℝ}

theorem hs_continuousOn (hσ : 0 ≤ σ) (hm : ∀ t ∈ J, MemHs σ (U t))
    (hc : ContinuousOn (fun t ↦ hsValue σ (U t)) J) : ContinuousOn U J :=
  ((hsDown hσ).continuous.comp_continuousOn hc).congr
    (fun t ht ↦ (hsDown_hsValue hσ (hm t ht)).symm)

theorem HasTimeTrace.space_continuous (h : HasTimeTrace σ U V J) (hσ : 0 ≤ σ) :
    ContinuousOn U J :=
  hs_continuousOn (add_nonneg hσ zero_le_one) h.high h.continuous_high

theorem HasTimeTrace.velocity_continuous (h : HasTimeTrace σ U V J) (hσ : 0 ≤ σ) :
    ContinuousOn V J :=
  hs_continuousOn hσ h.velocity h.continuous_velocity

theorem HasTimeTrace.physical_deriv (h : HasTimeTrace σ U V J) (hσ : 0 ≤ σ) (ht : t ∈ J) :
    HasDerivWithinAt U (V t) J t := by
  have hd := ((hsDown hσ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    (h.derivative t ht)
  rw [← hsDown_hsValue hσ (h.velocity t ht)]
  exact hd.congr (fun r hr ↦ (hsDown_hsValue hσ (h.low r hr)).symm)
    (hsDown_hsValue hσ (h.low t ht)).symm

theorem trace_unique (hσ : 0 ≤ σ) (hT : 0 < T)
    (h : HasTimeTrace σ U V (Icc 0 T)) (h' : HasTimeTrace σ W Z (Icc 0 T))
    (he : U =ᵐ[closedTime 0 T] W) :
    EqOn U W (Icc 0 T) ∧ EqOn V Z (Icc 0 T) := by
  have hUW := same_curve hT (h.space_continuous hσ) (h'.space_continuous hσ) he
  refine ⟨hUW,fun t ht ↦ ?_⟩
  have hd : HasDerivWithinAt W (V t) (Icc 0 T) t :=
    (h.physical_deriv hσ ht).congr (fun _ hr ↦ (hUW hr).symm) (hUW ht).symm
  have hu := uniqueDiffOn_Icc hT t ht
  exact (hd.derivWithin hu).symm.trans ((h'.physical_deriv hσ ht).derivWithin hu)

theorem duhamel_trace_unique (hσ : 0 ≤ σ) (hT : 0 < T)
    (hF : IntegrableHs σ F (closedTime 0 T))
    (h : HasTimeTrace σ U V (Icc 0 T)) (he : U =ᵐ[closedTime 0 T] duhamel F) :
    EqOn U (duhamel F) (Icc 0 T) ∧ EqOn V (duhamelVelocity F) (Icc 0 T) :=
  trace_unique hσ hT h (duhamel_timeTrace hσ hT hF) he

end Strauss.Ten
