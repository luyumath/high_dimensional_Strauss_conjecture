module

public import Strauss.Ten.HalfLineTrace

/-! Pasting at matching position and opposite speed in the weighted Fourier realization. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ : ℝ} {U V W Z : ℝ → L2 n}

theorem extendCurve_memHs (h : ∀ t ∈ Ici (0 : ℝ), MemHs σ (U t))
    (h' : ∀ t ∈ Ici (0 : ℝ), MemHs σ (W t)) (t : ℝ) :
    MemHs σ (extendCurve U W t) := by
  by_cases ht : 0 ≤ t
  · rw [extendCurve_future ht]
    exact h t ht
  rw [extendCurve,ite_eq_right ht]
  exact h' (-t) (neg_nonneg.mpr (le_of_not_ge ht))

theorem extendCurve_hsValue (σ : ℝ) (U W : ℝ → L2 n) :
    (fun t ↦ hsValue σ (extendCurve U W t)) =
      extendCurve (fun t ↦ hsValue σ (U t)) (fun t ↦ hsValue σ (W t)) := by
  funext t
  simp only [extendCurve]
  split <;> rfl

theorem extendCurve_velocityValue (V : ℝ → L2 n) (h : ∀ t ∈ Ici (0 : ℝ), MemHs σ (Z t)) :
    (fun t ↦ hsValue σ (extendCurve V (-Z) t)) =
      extendCurve (fun t ↦ hsValue σ (V t)) (-(fun t ↦ hsValue σ (Z t))) := by
  funext t
  simp only [extendCurve,Pi.neg_apply]
  split
  · rfl
  next ht => exact hsValue_neg (h _ (neg_nonneg.mpr (le_of_not_ge ht)))

theorem trace_extendCurve (hu : HasTimeTrace σ U V (Ici 0))
    (hw : HasTimeTrace σ W Z (Ici 0)) (h : U 0 = W 0) (hd : V 0 = -Z 0) :
    HasTimeTrace σ (extendCurve U W) (extendCurve V (-Z)) univ := by
  have he : hsValue σ (V 0) = -hsValue σ (Z 0) := by
    rw [hd,hsValue_neg (hw.velocity 0 le_rfl)]
  refine ⟨fun t _ ↦ extendCurve_memHs hu.high hw.high t,
    fun t _ ↦ extendCurve_memHs hu.low hw.low t, fun t _ ↦
      extendCurve_memHs hu.velocity (fun r hr ↦ memHs_neg (hw.velocity r hr)) t,?_,?_,?_⟩
  · rw [extendCurve_hsValue]
    exact (continuous_extendCurve hu.continuous_high hw.continuous_high
      (congrArg (hsValue (σ+1)) h)).continuousOn
  · rw [extendCurve_velocityValue V hw.velocity]
    exact (continuous_extendCurve hu.continuous_velocity hw.continuous_velocity.neg he).continuousOn
  intro t _
  rw [extendCurve_hsValue,congrFun (extendCurve_velocityValue V hw.velocity) t]
  exact (hasDerivAt_extendCurve hu.derivative hw.derivative (congrArg (hsValue σ) h)
    he t).hasDerivWithinAt

end Strauss.Ten
