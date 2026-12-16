module

public import Strauss.Ten.RealDuhamel

/-! Passing between (5.17) on the half-line and local real representatives, then applying 5.A12. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {v w : TenPath p h₂ h₃} {h k : L2 10} {T t : ℝ}
variable {u z : ℝ × Space 10 → ℝ} {U V : ℝ → L2 10}

theorem integral_path_sections (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hu : RealSections u (iterateField p h₂ h₃ h k v)) :
    PathSections p h₂ h₃ v u forwardTime := by
  have ht : ∀ᵐ t ∂forwardTime, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  filter_upwards [ht,hv.2.2] with t ht' he
  exact he.trans (hu.2 t ht').symm

theorem integral_section_equation (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hu : RealSections u (iterateField p h₂ h₃ h k v)) (ht : 0 ≤ t) :
    iterateField p h₂ h₃ h k v t = wave t h k + duhamel (sectionForce p u) t := by
  have he : PathSections p h₂ h₃ v u (closedTime 0 t) :=
    ae_mono (closedTime_forward le_rfl) (integral_path_sections p h₂ h₃ hv hu)
  rw [integral_equation,section_duhamel p h₂ h₃ he (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩)]

theorem integral_localDuhamel (hv : IsIntegralPath p h₂ h₃ h k v forwardTime)
    (hu : RealSections u (iterateField p h₂ h₃ h k v)) : LocalDuhamel p h₂ h₃ h k u := by
  refine ⟨hu.1,fun T _ ↦ ⟨v,(integral_path_mono p h₂ h₃ hv (closedTime_forward le_rfl)).1,
    ae_mono (closedTime_forward le_rfl) (integral_path_sections p h₂ h₃ hv hu)⟩,?_⟩
  have ht : ∀ᵐ t ∂timeMeasure, 0 ≤ t := ae_restrict_mem measurableSet_Ici
  filter_upwards [ht] with t ht'
  rw [← integral_section_equation p h₂ h₃ hv hu ht']
  exact hu.2 t ht'

theorem localDuhamel_unique (hu : LocalDuhamel p h₂ h₃ h k u)
    (hz : LocalDuhamel p h₂ h₃ h k z) : u =ᵐ[spaceTimeMeasure 10] z := by
  apply (Measure.ae_prod_iff_ae_ae (μ := forwardTime) (ν := volume)
    (p := fun a ↦ u a = z a) (measurableSet_eq_fun hu.1 hz.1)).mpr
  apply ae_forward_of_finite
  intro T hT
  obtain ⟨v,hv,he⟩ := localDuhamel_path p h₂ h₃ hu hT
  obtain ⟨w,hw,hf⟩ := localDuhamel_path p h₂ h₃ hz hT
  filter_upwards [finite_unique p h₂ h₃ hT hv hw,he,hf] with t ht he' hf'
  rw [← ht] at hf'
  filter_upwards [he',hf'] with x hx hy
  exact Complex.ofReal_injective (hx.symm.trans hy)

theorem localDuhamel_same (hu : LocalDuhamel p h₂ h₃ h k u)
    (hz : LocalDuhamel p h₂ h₃ h k z) (he : RealSections u U) (hf : RealSections z V)
    (hU : ContinuousOn U Strauss.time) (hV : ContinuousOn V Strauss.time) : EqOn U V Strauss.time := by
  have ha : ∀ᵐ t ∂forwardTime, ∀ᵐ x ∂volume, u (t,x) = z (t,x) :=
    Measure.ae_ae_of_ae_prod (localDuhamel_unique p h₂ h₃ hu hz)
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hT : 0 < (N:ℝ) := lt_of_le_of_lt ht hN
  refine same_curve hT (hU.mono Icc_subset_Ici_self) (hV.mono Icc_subset_Ici_self) ?_
    (show t ∈ Icc 0 (N:ℝ) from ⟨ht,hN.le⟩)
  have hm : ∀ᵐ r ∂closedTime 0 N, r ∈ Icc 0 (N:ℝ) := ae_restrict_mem measurableSet_Icc
  filter_upwards [hm,ae_mono (closedTime_forward le_rfl) ha] with r hr hr'
  apply Lp.ext
  filter_upwards [hr',he.2 r hr.1,hf.2 r hr.1] with x hx hy hw
  exact hy.symm.trans ((congrArg Complex.ofReal hx).trans hw)

end Strauss.Ten
