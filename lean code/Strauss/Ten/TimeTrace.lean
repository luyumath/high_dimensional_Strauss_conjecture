module

public import Strauss.Ten.TraceFubini
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The Sobolev time trace, with the derivative taken within the actual interval. -/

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

variable {U V : ℝ → L2 n} {J : Set ℝ}

/-- The unweighted arguments are physical L² classes. The continuity and derivative
use isometric Fourier coordinates in the indicated Sobolev spaces. -/
structure HasTimeTrace (σ : ℝ) (U V : ℝ → L2 n) (J : Set ℝ) : Prop where
  high : ∀ t ∈ J, MemHs (σ+1) (U t)
  low : ∀ t ∈ J, MemHs σ (U t)
  velocity : ∀ t ∈ J, MemHs σ (V t)
  continuous_high : ContinuousOn (fun t ↦ hsValue (σ+1) (U t)) J
  continuous_velocity : ContinuousOn (fun t ↦ hsValue σ (V t)) J
  derivative : ∀ t ∈ J, HasDerivWithinAt (fun r ↦ hsValue σ (U r)) (hsValue σ (V t)) J t

theorem HasTimeTrace.c1 (h : HasTimeTrace σ U V J) (hu : UniqueDiffOn ℝ J) :
    ContDiffOn ℝ 1 (fun r ↦ hsValue σ (U r)) J := by
  refine (contDiffOn_one_iff_derivWithin hu).mpr ⟨fun t ht ↦
    (h.derivative t ht).differentiableWithinAt,h.continuous_velocity.congr ?_⟩
  exact fun t ht ↦ (h.derivative t ht).derivWithin (hu t ht)

theorem duhamel_derivative (hσ : 0 ≤ σ) (hF : IntegrableHs σ F (closedTime 0 T))
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ hsValue σ (duhamel F r))
      (hsValue σ (duhamelVelocity F t)) (Icc 0 T) t := by
  have hc := continuousOn_duhamelVelocity_hs hσ hF
  let _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    ((hc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    (hc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hc t ht)
  exact hd.congr (fun _ hr ↦ duhamel_velocity_primitive hσ hF hr)
    (duhamel_velocity_primitive hσ hF ht)

theorem duhamel_timeTrace (hσ : 0 ≤ σ) (hT : 0 < T)
    (hF : IntegrableHs σ F (closedTime 0 T)) :
    HasTimeTrace σ (duhamel F) (duhamelVelocity F) (Icc 0 T) :=
  ⟨fun _ ht ↦ (duhamel_gain hσ hF ht).1,
   fun _ ht ↦ (duhamel_hs hσ hF ht).1,
   fun _ ht ↦ (duhamelVelocity_hs hσ hF ht).1,
   continuousOn_duhamel_gain hσ hT.le hF,continuousOn_duhamelVelocity_hs hσ hF,
   fun _ ht ↦ duhamel_derivative hσ hF ht⟩

theorem duhamel_c1 (hσ : 0 ≤ σ) (hT : 0 < T) (hF : IntegrableHs σ F (closedTime 0 T)) :
    ContDiffOn ℝ 1 (fun t ↦ hsValue σ (duhamel F t)) (Icc 0 T) :=
  (duhamel_timeTrace hσ hT hF).c1 (uniqueDiffOn_Icc hT)

theorem duhamel_initial (F : ℝ → L2 n) :
    duhamel F 0 = 0 ∧ duhamelVelocity F 0 = 0 :=
  ⟨duhamel_zero F,duhamelVelocity_zero F⟩

end Strauss.Ten
