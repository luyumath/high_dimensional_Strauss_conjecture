module

public import Strauss.Ten.PathForce

/-! The spatial mean-value and Hölder estimate integrated in time, retaining the factor p. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}


theorem pointForce_sub {f g : TenPoint p h₂ h₃} (hf : spaceSize p h₂ h₃ f < ⊤)
    (hg : spaceSize p h₂ h₃ g < ⊤) :
    ‖pointForce p h₂ h₃ f - pointForce p h₂ h₃ g‖ₑ ≤ ENNReal.ofReal p *
      ((‖higherValue p h₂ h₃ f‖ₑ + ‖higherValue p h₂ h₃ g‖ₑ) ^ (p-1) * ‖f-g‖ₑ) :=
  power_lp_sub_le (eRho0_gt p h₂ h₃) (eRho1_gt p h₂ h₃)
    (eRho0_ne_top p h₂ h₃) (eRho1_ne_top p h₂ h₃) (one_lt_two.trans_le h₂)
    (ten_power_indices p h₂ h₃).1 (higher_point p h₂ h₃ hf).1 (higher_point p h₂ h₃ hg).1
    (pointForce_ae p h₂ h₃ hf) (pointForce_ae p h₂ h₃ hg)

theorem force_sub_integral {v w : TenPath p h₂ h₃}
    (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ) :
    eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 μ ≤ ENNReal.ofReal p *
      (∫⁻ t, (‖higherValue p h₂ h₃ (v t)‖ₑ + ‖higherValue p h₂ h₃ (w t)‖ₑ) ^ (p-1) *
        ‖v t-w t‖ₑ ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm
    ((pathForce_meas p h₂ h₃ hv.1).sub (pathForce_meas p h₂ h₃ hw.1)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ten_ae_point p h₂ h₃ hv,ten_ae_point p h₂ h₃ hw] with t ht ht'
  exact pointForce_sub p h₂ h₃ ht ht'

end Strauss.Ten
