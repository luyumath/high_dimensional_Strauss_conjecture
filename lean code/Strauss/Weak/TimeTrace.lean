module

public import Strauss.Weak.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PDE.Analysis.Integration.Primitive.Local

/-! The time trace in Section 1.5 and the limit argument of Section 4.1. -/

public section

open MeasureTheory Set
open scoped Topology

namespace Strauss
namespace Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {u v : ℝ → E}

/-- On [0, ∞) the primitive has the given derivative, including the right derivative at zero. -/
theorem time_primitive (hv : ContinuousOn v time) (t : ℝ) (ht : t ∈ time) :
    HasDerivWithinAt (fun s => ∫ τ in (0 : ℝ)..s, v τ) (v t) time t :=
  have ht₀ : 0 ≤ t := ht
  have ht₁ : t < t + 1 := lt_add_one t
  have he : uIcc 0 (t + 1) = Icc 0 (t + 1) := uIcc_of_le (ht₀.trans ht₁.le)
  have hI : uIcc 0 (t + 1) ∈ 𝓝[time] t := by
    rw [he, ← Ici_inter_Iic]
    exact inter_mem_nhdsWithin time (Iic_mem_nhds ht₁)
  have hvI : ContinuousOn v (uIcc 0 (t + 1)) :=
    hv.mono (he.subset.trans Icc_subset_Ici_self)
  (PDE.Analysis.hasDerivWithinAt_intervalIntegral_uIcc hvI left_mem_uIcc
    (he.symm.subset ⟨ht₀, ht₁.le⟩)).mono_of_mem_nhdsWithin hI

/-- Equivalence between the integral identity and the time derivative in Section 1.5. -/
theorem time_derivative_iff_integral (hv : ContinuousOn v time) :
    (∀ t ∈ time, HasDerivWithinAt u (v t) time t) ↔
      ∀ t ∈ time, u t = u 0 + ∫ s in (0 : ℝ)..t, v s :=
  ⟨fun hd t ht =>
    have hut : ContinuousOn u time := fun s hs => (hd s hs).continuousWithinAt
    have hi : (∫ s in (0 : ℝ)..t, v s) = u t - u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
        (hut.mono Icc_subset_Ici_self)
        (fun s hs => (hd s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1))
        ((hv.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht)
    by rw [hi, add_sub_cancel],
    fun h t ht => ((time_primitive hv t ht).const_add (u 0)).congr h (h t ht)⟩

theorem time_contDiffOn (hv : ContinuousOn v time)
    (hi : ∀ t ∈ time, u t = u 0 + ∫ s in (0 : ℝ)..t, v s) :
    ContDiffOn ℝ 1 u time ∧ EqOn (derivWithin u time) v time :=
  have hd := (time_derivative_iff_integral hv).mpr hi
  have hu : UniqueDiffOn ℝ time := uniqueDiffOn_Ici 0
  have he : EqOn (derivWithin u time) v time := fun t ht =>
    (hd t ht).derivWithin (hu t ht)
  ⟨(contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun t ht => (hd t ht).differentiableWithinAt, hv.congr he⟩, he⟩

end Weak

end Strauss
end
