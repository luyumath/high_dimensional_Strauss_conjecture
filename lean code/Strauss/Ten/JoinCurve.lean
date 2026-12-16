module

public import Strauss.Ten.ExtendWeak

/-! Gluing traces and one-sided derivatives under time reflection. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set Metric
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {E : Type*} {U W : ℝ → E}

def extendCurve (U W : ℝ → E) (t : ℝ) : E := if 0 ≤ t then U t else W (-t)

theorem extendCurve_future {t : ℝ} (ht : 0 ≤ t) : extendCurve U W t = U t :=
  ite_eq_left ht

theorem extendCurve_past (h : U 0 = W 0) {t : ℝ} (ht : t ≤ 0) :
    extendCurve U W t = W (-t) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simpa only [neg_zero, extendCurve_future le_rfl] using h
  exact ite_eq_right ht'.not_ge

theorem continuous_extendCurve [TopologicalSpace E]
    (hU : ContinuousOn U (Ici 0)) (hW : ContinuousOn W (Ici 0)) (h : U 0 = W 0) :
    Continuous (extendCurve U W) := by
  have h₁ : ContinuousOn (extendCurve U W) (Iic 0) :=
    (hW.comp continuous_neg.continuousOn (fun _ ht ↦ neg_nonneg.mpr ht)).congr
      (fun _ ht ↦ extendCurve_past h ht)
  have h₂ : ContinuousOn (extendCurve U W) (Ici 0) :=
    hU.congr fun _ ht ↦ extendCurve_future ht
  have hu := h₁.union_of_isClosed h₂ isClosed_Iic isClosed_Ici
  rw [Iic_union_Ici] at hu
  exact continuousOn_univ.mp hu

theorem hasDerivAt_extendCurve [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V Z : ℝ → E} (hU : ∀ t ≥ 0, HasDerivWithinAt U (V t) (Ici 0) t)
    (hW : ∀ t ≥ 0, HasDerivWithinAt W (Z t) (Ici 0) t)
    (h : U 0 = W 0) (hd : V 0 = -Z 0) (t : ℝ) :
    HasDerivAt (extendCurve U W) (extendCurve V (-Z) t) t := by
  have h₁ (ht : t ≤ 0) :
      HasDerivWithinAt (extendCurve U W) (extendCurve V (-Z) t) (Iic 0) t := by
    rw [extendCurve_past (show V 0 = (-Z) 0 from hd) ht, Pi.neg_apply]
    have hneg : HasDerivWithinAt (fun x : ℝ ↦ -x) (-1) (Iic 0) t :=
      (hasDerivAt_id' t).neg.hasDerivWithinAt
    have h' := (hW (-t) (neg_nonneg.mpr ht)).scomp t hneg (fun _ hx ↦ neg_nonneg.mpr hx)
    rw [neg_one_smul] at h'
    exact h'.congr (fun _ hx ↦ extendCurve_past h hx) (extendCurve_past h ht)
  have h₂ (ht : 0 ≤ t) :
      HasDerivWithinAt (extendCurve U W) (extendCurve V (-Z) t) (Ici 0) t := by
    rw [extendCurve_future ht]
    exact (hU t ht).congr (fun _ hx ↦ extendCurve_future hx) (extendCurve_future ht)
  rcases lt_trichotomy t 0 with ht | ht | ht
  · exact (h₁ ht.le).hasDerivAt (Iic_mem_nhds ht)
  · have ha := (h₁ ht.le).union (h₂ ht.ge)
    rw [Iic_union_Ici] at ha
    exact hasDerivWithinAt_univ.mp ha
  exact (h₂ ht.le).hasDerivAt (Ici_mem_nhds ht)

end Strauss.Ten
