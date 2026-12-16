module

public import Strauss.Ten.LinearTrace

/-! Reality of the velocity at every time, including the end of a closed slab. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t T : ℝ}

theorem waveCos_real {k : L2 n} (hk : AEReal (⇑k)) (ht : 0 ≤ t) :
    AEReal (⇑(waveCosPropagator ℂ t k)) := by
  have h := wave_aeReal ht hk (AEReal_zero n 2)
  rwa [wave_eq_propagators,map_zero,add_zero] at h

theorem duhamelVelocity_real {F : ℝ → L2 n} (hf : Integrable F forwardTime)
    (hr : ∀ᵐ τ ∂forwardTime, AEReal (⇑(F τ))) (ht : 0 ≤ t) :
    AEReal (⇑(duhamelVelocity F t)) := by
  have hI := cos_interval (hf.mono_measure (closedTime_forward (b := t) le_rfl))
    (right_mem_Icc.mpr ht)
  rw [duhamelVelocity_eq,interval_eq_closed _ ht]
  apply integral_aeReal ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hI)
  have hm : ∀ᵐ τ ∂closedTime 0 t, τ ∈ Icc 0 t := ae_restrict_mem measurableSet_Icc
  filter_upwards [ae_mono (closedTime_forward le_rfl) hr,hm] with τ hτ hτ'
  exact waveCos_real hτ (sub_nonneg.mpr hτ'.2)

theorem integral_velocity_real (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
    {h k g : L2 10} {v : TenPath p h₂ h₃} (hk : AEReal (⇑k)) (hg : AEReal (⇑g))
    (hv : IsIntegralPath p h₂ h₃ h k v forwardTime) (ht : 0 ≤ t) :
    AEReal (⇑(linearVelocity g k (pathForce p h₂ h₃ v) t)) :=
  AEReal_add (wave_aeReal ht hk hg)
    (duhamelVelocity_real (integrable_of_integrableHs (ten_s_pos p h₂ h₃).le
      (integral_forcing p h₂ h₃ hv).1) (pathForce_real p h₂ h₃ hv.1) ht)

end Strauss.Ten
