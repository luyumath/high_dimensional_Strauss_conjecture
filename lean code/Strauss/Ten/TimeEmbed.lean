module

public import Strauss.Ten.TenPaths

/-! The two higher-exponent terms in (5.10) on an arbitrary time measure. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

theorem higher_bounds :
    ∃ A : ℝ, 0 < A ∧ ∀ f : TenPoint p h₂ h₃, spaceSize p h₂ h₃ f < ⊤ →
      ⇑f =ᵐ[volume] ⇑(higherValue p h₂ h₃ f) ∧
      higherSize p h₂ h₃ f ≤ ENNReal.ofReal A * spaceSize p h₂ h₃ f ∧
      ‖higherValue p h₂ h₃ f‖ₑ ≤ ENNReal.ofReal A * spaceSize p h₂ h₃ f := by
  obtain ⟨A,hA,h⟩ := higher_embed p h₂ h₃
  refine ⟨A,hA,fun f hf ↦ ?_⟩
  obtain ⟨he,hn⟩ := h f hf
  exact ⟨he,le_self_add.trans (le_self_add.trans hn),le_add_self.trans (le_self_add.trans hn)⟩

theorem higher_point {f : TenPoint p h₂ h₃} (hf : spaceSize p h₂ h₃ f < ⊤) :
    ⇑f =ᵐ[volume] ⇑(higherValue p h₂ h₃ f) ∧ higherSize p h₂ h₃ f < ⊤ := by
  obtain ⟨A,_,h⟩ := higher_bounds p h₂ h₃
  obtain ⟨he,hn,_⟩ := h f hf
  exact ⟨he,hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)⟩

theorem time_embed :
    ∃ A : ℝ, 0 < A ∧ ∀ (μ : Measure ℝ) (v : TenPath p h₂ h₃), InTenBesov p h₂ h₃ v μ →
      timeBesov (1/6) (eRho1_ne_top p h₂ h₃) (higherValue p h₂ h₃ ∘ v)
          (ENNReal.ofReal p) μ ≤ ENNReal.ofReal A * pathSize p h₂ h₃ v μ ∧
      eLpNorm (higherValue p h₂ h₃ ∘ v) (ENNReal.ofReal p) μ ≤
          ENNReal.ofReal A * pathSize p h₂ h₃ v μ := by
  obtain ⟨A,hA,h⟩ := higher_bounds p h₂ h₃
  refine ⟨A,hA,fun μ v hv ↦ ?_⟩
  rw [pathSize,timeBesov,timeBesov,← eLpNorm_const_mul_ennreal_of_pos (timeExponent_pos p h₂)]
  constructor
  · refine eLpNorm_mono_eNorm_ae (higher_size_meas p h₂ h₃ hv.1).aestronglyMeasurable ?_
    filter_upwards [ten_ae_point p h₂ h₃ hv] with t ht
    simp only [eNorm_eq_self]
    exact (h _ ht).2.1
  · refine eLpNorm_mono_eNorm_ae (higher_meas p h₂ h₃ hv.1) ?_
    filter_upwards [ten_ae_point p h₂ h₃ hv] with t ht
    simp only [eNorm_eq_self]
    exact (h _ ht).2.2

theorem higher_time_mem {v : TenPath p h₂ h₃} (hv : InTenBesov p h₂ h₃ v μ) :
    MemTimeBesov (1/6) (eRho1_ne_top p h₂ h₃) (higherValue p h₂ h₃ ∘ v) (ENNReal.ofReal p) μ ∧
      MemLp (higherValue p h₂ h₃ ∘ v) (ENNReal.ofReal p) μ := by
  obtain ⟨_,_,h⟩ := time_embed p h₂ h₃
  obtain ⟨hb,hl⟩ := h μ v hv
  have hn := lt_top_iff_ne_top.mpr hv.2
  exact ⟨⟨higher_meas p h₂ h₃ hv.1,
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)).ne⟩,
    hl.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)⟩

end Strauss.Ten
