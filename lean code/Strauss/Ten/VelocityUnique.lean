module

public import Strauss.Ten.SameCurve
public import Strauss.Ten.RealVelocity

/-! The velocities agree at both endpoints as well as in the interior of every comparison interval. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {v w : TenPath p h₂ h₃} {h k : L2 10} {T : ℝ}

theorem finite_velocity_unique (hT : 0 < T)
    (hv : IsIntegralPath p h₂ h₃ h k v (closedTime 0 T))
    (hw : IsIntegralPath p h₂ h₃ h k w (closedTime 0 T)) :
    EqOn (duhamelVelocity (pathForce p h₂ h₃ v))
      (duhamelVelocity (pathForce p h₂ h₃ w)) (Icc 0 T) := by
  have he := pathForce_congr p h₂ h₃ (finite_unique p h₂ h₃ hT hv hw)
  have hd : EqOn (duhamel (pathForce p h₂ h₃ v))
      (duhamel (pathForce p h₂ h₃ w)) (Icc 0 T) := by
    intro t ht
    apply duhamel_congr
    rw [uIoc_of_le ht.1]
    exact (ae_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) le_rfl)) he
  have hs := (ten_s_pos p h₂ h₃).le
  intro t ht
  have h1 := (duhamel_timeTrace hs hT (integral_forcing p h₂ h₃ hv).1).physical_deriv hs ht
  have h2 := (duhamel_timeTrace hs hT (integral_forcing p h₂ h₃ hw).1).physical_deriv hs ht
  have hu := uniqueDiffOn_Icc hT t ht
  exact (h1.derivWithin hu).symm.trans
    ((h2.congr (fun _ hx ↦ hd hx) (hd ht)).derivWithin hu)

theorem local_velocity_unique (hv : LocalIntegralPath p h₂ h₃ h k v)
    (hw : LocalIntegralPath p h₂ h₃ h k w) (a : L2 10) :
    EqOn (linearVelocity a k (pathForce p h₂ h₃ v))
      (linearVelocity a k (pathForce p h₂ h₃ w)) Strauss.time := by
  intro t ht
  obtain ⟨N,hN⟩ := exists_nat_gt t
  have hT : 0 < (N:ℝ) := lt_of_le_of_lt ht hN
  have he := finite_velocity_unique p h₂ h₃ hT (hv _ hT) (hw _ hT)
    (show t ∈ Icc 0 (N:ℝ) from ⟨ht,hN.le⟩)
  rw [linearVelocity,linearVelocity,he]

end Strauss.Ten
