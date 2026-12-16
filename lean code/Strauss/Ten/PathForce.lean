module

public import Strauss.Ten.TimeEmbed
public import Strauss.Ten.PowerProduct
public import Strauss.Ten.HsSource

/-! The L² realization of |v|ᵖ and the two factors in the spatial Hˢ product bound. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

def pointForce (f : TenPoint p h₂ h₃) : L2 10 := spatialValue 2 (powerValue p ∘ ⇑f)

def pathForce (v : TenPath p h₂ h₃) (t : ℝ) : L2 10 := pointForce p h₂ h₃ (v t)

theorem pointForce_ae {f : TenPoint p h₂ h₃} (hf : spaceSize p h₂ h₃ f < ⊤) :
    ⇑(pointForce p h₂ h₃ f) =ᵐ[volume] powerValue p ∘ ⇑f :=
  spatialValue_ae (power_mem_lp (eRho0_gt p h₂ h₃) (eRho1_gt p h₂ h₃)
    (eRho0_ne_top p h₂ h₃) (eRho1_ne_top p h₂ h₃) (one_lt_two.trans_le h₂)
    (ten_power_indices p h₂ h₃).1 (higher_point p h₂ h₃ hf).1)

theorem pointForce_real {f : TenPoint p h₂ h₃} (hf : spaceSize p h₂ h₃ f < ⊤) :
    AEReal (⇑(pointForce p h₂ h₃ f)) := by
  filter_upwards [pointForce_ae p h₂ h₃ hf] with x hx
  rw [hx,Function.comp_apply,powerValue,Complex.ofReal_im]

theorem pathForce_meas {v : TenPath p h₂ h₃} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (pathForce p h₂ h₃ v) μ :=
  spatialValue_comp_meas ENNReal.ofNat_ne_top hv (powerValue_continuous (two_pos.trans_le h₂))

theorem pathForce_real {v : TenPath p h₂ h₃} (hv : InTenBesov p h₂ h₃ v μ) :
    realPath (pathForce p h₂ h₃ v) μ :=
  (ten_ae_point p h₂ h₃ hv).mono fun _ ht ↦ pointForce_real p h₂ h₃ ht

theorem pathForce_ae {v : TenPath p h₂ h₃} (hv : InTenBesov p h₂ h₃ v μ) :
    ∀ᵐ t ∂μ, ⇑(pathForce p h₂ h₃ v t) =ᵐ[volume] powerValue p ∘ ⇑(v t) :=
  (ten_ae_point p h₂ h₃ hv).mono fun _ ht ↦ pointForce_ae p h₂ h₃ ht

theorem pointForce_bound :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ f : TenPoint p h₂ h₃,
      AEReal (⇑f) → spaceSize p h₂ h₃ f < ⊤ →
      MemHs (s p h₂ h₃) (pointForce p h₂ h₃ f) ∧
      eHsNorm (s p h₂ h₃) (pointForce p h₂ h₃ f) ≤
        B * (higherSize p h₂ h₃ f ^ (p-1) * spaceSize p h₂ h₃ f) := by
  obtain ⟨B,hB,h⟩ := ten_power_lp p h₂ h₃
  refine ⟨B,hB,fun f hr hf ↦ ?_⟩
  obtain ⟨he,hg⟩ := higher_point p h₂ h₃ hf
  obtain ⟨hm,hH,hb⟩ := h f _ hr (Rd.toTemperedDistribution_eq_of_ae_eq he) hf hg
  rw [pointForce,spatialValue_eq hm]
  exact ⟨hH,hb⟩

end Strauss.Ten
