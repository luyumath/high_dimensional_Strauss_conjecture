module

public import Strauss.Ten.WeakTerm
public import Strauss.Ten.VelocityUnique

/-! The integral equation for real measurable representatives. The local comparison class has no size condition. -/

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
variable {u z : ℝ × Space 10 → ℝ} {μ : Measure ℝ}

def sectionForce (p : ℝ) (u : ℝ × Space 10 → ℝ) (t : ℝ) : L2 10 :=
  spatialValue 2 (fun x ↦ (absPower p (u (t,x)) : ℂ))

def PathSections (v : TenPath p h₂ h₃) (u : ℝ × Space 10 → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ᵐ t ∂μ, ⇑(v t) =ᵐ[volume] (fun x ↦ (u (t,x) : ℂ))

def LocalDuhamel (h k : L2 10) (u : ℝ × Space 10 → ℝ) : Prop :=
  Measurable u ∧
  (∀ T > 0, ∃ v : TenPath p h₂ h₃,
    InTenBesov p h₂ h₃ v (closedTime 0 T) ∧ PathSections p h₂ h₃ v u (closedTime 0 T)) ∧
  ∀ᵐ t ∂timeMeasure, (fun x ↦ (u (t,x) : ℂ)) =ᵐ[volume]
    ⇑(wave t h k + duhamel (sectionForce p u) t)

theorem sectionForce_eq (he : PathSections p h₂ h₃ v u μ) :
    sectionForce p u =ᵐ[μ] pathForce p h₂ h₃ v := by
  filter_upwards [he] with t ht
  apply spatialValue_congr
  filter_upwards [ht] with x hx
  exact (powerValue_real p _).symm.trans (congrArg (powerValue p) hx.symm)

theorem sectionForce_ae (hv : InTenBesov p h₂ h₃ v μ) (he : PathSections p h₂ h₃ v u μ) :
    ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, sectionForce p u t x = (absPower p (u (t,x)) : ℂ) := by
  filter_upwards [sectionForce_eq p h₂ h₃ he,pathForce_ae p h₂ h₃ hv,he] with t ht ha hb
  rw [ht]
  filter_upwards [ha,hb] with x hx hy
  exact hx.trans ((congrArg (powerValue p) hy).trans (powerValue_real _ _))

theorem section_duhamel (he : PathSections p h₂ h₃ v u (closedTime 0 T)) (ht : t ∈ Icc 0 T) :
    duhamel (sectionForce p u) t = duhamel (pathForce p h₂ h₃ v) t := by
  apply duhamel_congr
  rw [uIoc_of_le ht.1]
  exact (ae_mono (Measure.restrict_mono
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl))
    (sectionForce_eq p h₂ h₃ he)

theorem localDuhamel_path (hu : LocalDuhamel p h₂ h₃ h k u) (hT : 0 < T) :
    ∃ v : TenPath p h₂ h₃, IsIntegralPath p h₂ h₃ h k v (closedTime 0 T) ∧
      PathSections p h₂ h₃ v u (closedTime 0 T) := by
  obtain ⟨v,hv,he⟩ := hu.2.1 T hT
  refine ⟨v,⟨hv,?_,?_⟩,he⟩
  · filter_upwards [he] with t ht
    filter_upwards [ht] with x hx
    rw [hx,Complex.ofReal_im]
  have hm : ∀ᵐ t ∂closedTime 0 T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  filter_upwards [hm,he,ae_mono (closedTime_forward le_rfl) hu.2.2] with t ht hs hd
  rw [integral_equation,← section_duhamel p h₂ h₃ he ht]
  exact hs.trans hd

end Strauss.Ten
