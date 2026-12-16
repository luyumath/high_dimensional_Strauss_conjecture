module

public import Strauss.Ten.CancelPast

/-! The two estimates on one short interval, without a smallness condition on either solution. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v w : TenPath p h₂ h₃}

variable {a b t T δ : ℝ} {h k : L2 10}

theorem integral_path_source (hv : IsIntegralPath p h₂ h₃ h k v μ) :
    Integrable (pathForce p h₂ h₃ v) μ :=
  integrable_of_integrableHs (ten_s_pos p h₂ h₃).le (integral_forcing p h₂ h₃ hv).1

theorem short_response (hv : IsIntegralPath p h₂ h₃ h k v (closedTime 0 T))
    (hw : IsIntegralPath p h₂ h₃ h k w (closedTime 0 T))
    (ha : 0 ≤ a) (hb : b ≤ T) (hpast : v =ᵐ[volume.restrict (Ico 0 a)] w) :
    eLpNorm (v-w) (ENNReal.ofReal p) (closedTime a b) ≤
      ENNReal.ofReal (tenC₀ p h₂ h₃) *
        eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 (closedTime a b) := by
  have hF := integral_path_source p h₂ h₃ hv
  have hG := integral_path_source p h₂ h₃ hw
  have hJ := closedTime_mono ha hb
  have hv' := integral_path_mono p h₂ h₃ hv hJ
  have hw' := integral_path_mono p h₂ h₃ hw hJ
  have he := cancel_linear h k hF hG ha hb
    (hpast.mono fun _ ht ↦ congrArg (pointForce p h₂ h₃) ht)
  rw [← extendSource_size ha b]
  exact response_sub_le p h₂ h₃ (ten_low p h₂ h₃) hv'.1.1 hw'.1.1 hv'.2.2 hw'.2.2
    (closedTime_forward ha) (extendSource_integrable ha ((hF.sub hG).mono_measure hJ)) he

theorem short_difference (hv : InTenBesov p h₂ h₃ v μ) (hw : InTenBesov p h₂ h₃ w μ)
    (hδ : 0 < δ) (hb : ∫⁻ t, pairMass p h₂ h₃ v w t ∂μ ≤ ENNReal.ofReal δ) :
    ENNReal.ofReal (tenC₀ p h₂ h₃) *
      eLpNorm (pathForce p h₂ h₃ v - pathForce p h₂ h₃ w) 1 μ ≤
    ENNReal.ofReal (p * tenC₀ p h₂ h₃ * (2 * δ ^ (1/p)) ^ (p-1)) *
      eLpNorm (v-w) (ENNReal.ofReal p) μ := by
  obtain ⟨hv',hw'⟩ := pairMass_small p h₂ h₃ hδ hv hw hb
  have h := force_sub_holder p h₂ h₃ hv hw
  rw [← mul_assoc] at h
  rw [mul_comm p (tenC₀ p h₂ h₃)]
  exact (mul_le_mul_right h _).trans (response_factor (tenC₀_pos p h₂ h₃).le
    (zero_le_two.trans h₂) (sub_nonneg.mpr (one_le_two.trans h₂))
    (Real.rpow_nonneg hδ.le _) hv' hw')

theorem eq_zero_of_half {d : ℝ≥0∞} (hd : d ≠ ⊤) (h : d ≤ ENNReal.ofReal (1/2) * d) :
    d = 0 := by
  by_contra h0
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] at he
  linarith [ENNReal.toReal_pos h0 hd]

theorem short_unique (hv : IsIntegralPath p h₂ h₃ h k v (closedTime 0 T))
    (hw : IsIntegralPath p h₂ h₃ h k w (closedTime 0 T))
    (ha : 0 ≤ a) (hb : b ≤ T) (hpast : v =ᵐ[volume.restrict (Ico 0 a)] w)
    (hδ : 0 < δ) (hs : p * tenC₀ p h₂ h₃ * (2 * δ ^ (1/p)) ^ (p-1) ≤ 1/2)
    (hm : ∫⁻ t, pairMass p h₂ h₃ v w t ∂closedTime a b ≤ ENNReal.ofReal δ) :
    v =ᵐ[closedTime a b] w := by
  have hJ := closedTime_mono ha hb
  have hv' := memTimeBesov_mono hv.1 hJ
  have hw' := memTimeBesov_mono hw.1 hJ
  have hf := ((ten_path_memLp p h₂ h₃ hv').sub (ten_path_memLp p h₂ h₃ hw')).eLpNorm_ne_top
  have h₁ := short_response p h₂ h₃ hv hw ha hb hpast
  have h₂' := short_difference p h₂ h₃ hv' hw' hδ hm
  have hz := eq_zero_of_half hf
    ((h₁.trans h₂').trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hs) _))
  exact ((eLpNorm_eq_zero_iff (timeExponent_pos p h₂).ne').mp hz).mono fun _ ht ↦
    sub_eq_zero.mp ht

end Strauss.Ten
