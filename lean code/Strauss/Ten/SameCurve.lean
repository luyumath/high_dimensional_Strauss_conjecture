module

public import Strauss.Ten.LocalUnique

/-! From agreement of sections to agreement at every time, including both endpoints. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {T : ℝ}

theorem same_curve {E : Type*} [NormedAddCommGroup E] {U V : ℝ → E} (hT : 0 < T)
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (he : U =ᵐ[closedTime 0 T] V) : EqOn U V (Icc 0 T) := by
  have hz : (fun t ↦ ‖(U-V) t‖) =ᵐ[closedTime 0 T] (fun _ ↦ (0:ℝ)) := by
    filter_upwards [he] with t ht
    rw [Pi.sub_apply,ht,sub_self,norm_zero]
  have h := Measure.eqOn_Icc_of_ae_eq volume hT.ne hz (hU.sub hV).norm continuousOn_const
  exact fun _ ht ↦ sub_eq_zero.mp (norm_eq_zero.mp (h ht))

theorem same_curve_product {n : ℕ} {U V : ℝ → L2 n} {f g : ℝ × Space n → ℂ}
    (hT : 0 < T) (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (hf : ∀ᵐ t ∂closedTime 0 T, (fun x ↦ f (t,x)) =ᵐ[volume] ⇑(U t))
    (hg : ∀ᵐ t ∂closedTime 0 T, (fun x ↦ g (t,x)) =ᵐ[volume] ⇑(V t))
    (he : f =ᵐ[(closedTime 0 T).prod volume] g) : EqOn U V (Icc 0 T) := by
  apply same_curve hT hU hV
  filter_upwards [hf,hg,Measure.ae_ae_of_ae_prod he] with t ht ht' he'
  have htfg : (fun x ↦ f (t,x)) =ᵐ[volume] (fun x ↦ g (t,x)) := he'
  exact Lp.ext (ht.symm.trans (htfg.trans ht'))

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v w : TenPath p h₂ h₃}

variable {h k : L2 10} {U V : ℝ → L2 10}

theorem integral_curve_unique (hT : 0 < T)
    (hv : IsIntegralPath p h₂ h₃ h k v (closedTime 0 T))
    (hw : IsIntegralPath p h₂ h₃ h k w (closedTime 0 T))
    (hU : ContinuousOn U (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T))
    (he : Represents (closedTime 0 T) v U) (he' : Represents (closedTime 0 T) w V) :
    EqOn U V (Icc 0 T) := by
  apply same_curve hT hU hV
  filter_upwards [finite_unique p h₂ h₃ hT hv hw,he,he'] with t ht hu hz
  rw [← ht] at hz
  exact Lp.ext (hu.symm.trans hz)

theorem local_curve_unique (hv : LocalIntegralPath p h₂ h₃ h k v)
    (hw : LocalIntegralPath p h₂ h₃ h k w)
    (hU : ContinuousOn U (Ici 0)) (hV : ContinuousOn V (Ici 0))
    (he : Represents forwardTime v U) (he' : Represents forwardTime w V) :
    EqOn U V (Ici 0) := by
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hT : 0 < (N:ℝ) := lt_of_le_of_lt ht hN
  exact integral_curve_unique p h₂ h₃ hT (hv _ hT) (hw _ hT)
    (hU.mono Icc_subset_Ici_self) (hV.mono Icc_subset_Ici_self)
    ((ae_mono (closedTime_forward le_rfl)) he) ((ae_mono (closedTime_forward le_rfl)) he')
    ⟨ht,hN.le⟩

end Strauss.Ten
