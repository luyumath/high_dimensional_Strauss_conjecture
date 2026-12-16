module

public import Strauss.Ten.SourceStrong
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The two integrations by parts in time with both boundary terms retained. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t a b T σ : ℝ} {J : Set ℝ}
variable {U V A F P Q R B : ℝ → L2 n}

/-- The two product rules for the boundary expression, using symmetry of Δ.
Here Q, R, B denote the first and second time derivatives and the wave operator on P. -/
theorem wave_boundary_deriv (hu : IsWaveSolutionOn U V A F J)
    (hp : IsWaveSolutionOn P Q R B J) (ht : t ∈ J) :
    HasDerivWithinAt (fun r ↦ inner ℂ (Q r) (U r) - inner ℂ (P r) (V r))
      (inner ℂ (B t) (U t) - inner ℂ (P t) (F t)) J t := by
  have h₁ := (hp.hasDerivWithinAt_deriv t ht).inner ℂ (hu.hasDerivWithinAt t ht)
  have h₂ := (hp.hasDerivWithinAt t ht).inner ℂ (hu.hasDerivWithinAt_deriv t ht)
  have hs := HasLap.symmetry (show HasLap (P t) (R t - B t) from hp.laplacian_eq t ht)
    (show HasLap (U t) (A t - F t) from hu.laplacian_eq t ht)
  rw [inner_sub_left,inner_sub_right] at hs
  apply (h₁.sub h₂).congr_deriv
  rw [sub_eq_iff_eq_add.mp hs]
  abel

theorem wave_green (hab : a ≤ b) (hu : IsWaveSolutionOn U V A F (Icc a b))
    (hp : IsWaveSolutionOn P Q R B (Icc a b))
    (hf : ContinuousOn F (Icc a b)) (hb : ContinuousOn B (Icc a b)) :
    (∫ t, inner ℂ (B t) (U t) - inner ℂ (P t) (F t) ∂closedTime a b) =
      (inner ℂ (Q b) (U b) - inner ℂ (P b) (V b)) -
      (inner ℂ (Q a) (U a) - inner ℂ (P a) (V a)) := by
  have hU : ContinuousOn U (Icc a b) :=
    fun t ht ↦ (hu.hasDerivWithinAt t ht).continuousWithinAt
  have hP : ContinuousOn P (Icc a b) :=
    fun t ht ↦ (hp.hasDerivWithinAt t ht).continuousWithinAt
  rw [← interval_eq_closed _ hab]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t ↦ inner ℂ (Q t) (U t) - inner ℂ (P t) (V t)) hab ?_ ?_ ?_
  · exact fun _ ht ↦ (wave_boundary_deriv hu hp ht).continuousWithinAt
  · exact fun _ ht ↦ (wave_boundary_deriv hu hp (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)
  · exact ((hb.inner hU).sub (hP.inner hf)).intervalIntegrable_of_Icc hab

theorem wave_initial_green (hT : 0 ≤ T) (hu : IsWaveSolutionOn U V A F (Icc 0 T))
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T))
    (hf : ContinuousOn F (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T))
    (hz : P T = 0) (hz' : Q T = 0) :
    (∫ t, inner ℂ (B t) (U t) - inner ℂ (P t) (F t) ∂closedTime 0 T) =
      inner ℂ (P 0) (V 0) - inner ℂ (Q 0) (U 0) := by
  rw [wave_green hT hu hp hf hb,hz,hz',inner_zero_left,inner_zero_left]
  abel

theorem CompactSource.duhamel_green (hT : 0 ≤ T)
    {Φ : ℝ → 𝓢(Space n, ℂ)} (hΦ : CompactSource Φ)
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T)) :
    (∫ t, inner ℂ (B t) (duhamel (sourceCurve Φ) t) -
      inner ℂ (P t) (sourceCurve Φ t) ∂closedTime 0 T) =
      inner ℂ (Q T) (duhamel (sourceCurve Φ) T) -
        inner ℂ (P T) (duhamelVelocity (sourceCurve Φ) T) := by
  rw [wave_green hT (hΦ.strong _) hp hΦ.continuous_curve.continuousOn hb,
    duhamel_zero,duhamelVelocity_zero,inner_zero_right,inner_zero_right,sub_zero,sub_zero]

end Strauss.Ten
