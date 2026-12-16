module

public import Strauss.Ten.WaveCast
public import Strauss.Ten.TenEmbed

/-! The two spatial exponents of (5.10), with a single measurable choice at the higher exponent. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

abbrev TenPoint := SpatialLp 10 (eRho0 p h₂ h₃)
abbrev TenPath := ℝ → TenPoint p h₂ h₃

abbrev spaceSize (f : TenPoint p h₂ h₃) :=
  lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) f

abbrev pathSize (v : TenPath p h₂ h₃) (μ : Measure ℝ) :=
  timeBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) v (ENNReal.ofReal p) μ

abbrev InTenBesov (v : TenPath p h₂ h₃) (μ : Measure ℝ) :=
  MemTimeBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) v (ENNReal.ofReal p) μ

def realPath {r : ℝ≥0∞} (v : ℝ → SpatialLp 10 r) (μ : Measure ℝ) : Prop :=
  ∀ᵐ t ∂μ, AEReal (⇑(v t))

def higherValue (f : TenPoint p h₂ h₃) : SpatialLp 10 (eRho1 p h₂ h₃) :=
  spatialValue (eRho1 p h₂ h₃) f

abbrev higherSize (f : TenPoint p h₂ h₃) :=
  lpBesov (1/6) (eRho1_ne_top p h₂ h₃) (higherValue p h₂ h₃ f)

theorem higher_embed :
    ∃ A : ℝ, 0 < A ∧ ∀ f : TenPoint p h₂ h₃, spaceSize p h₂ h₃ f < ⊤ →
      ⇑f =ᵐ[volume] ⇑(higherValue p h₂ h₃ f) ∧
      higherSize p h₂ h₃ f + ‖higherValue p h₂ h₃ f‖ₑ + ‖f‖ₑ ≤
        ENNReal.ofReal A * spaceSize p h₂ h₃ f := by
  obtain ⟨A,hA,h⟩ := ten_embed p h₂ h₃
  refine ⟨A,hA,fun f hf ↦ ?_⟩
  obtain ⟨g,he,hg⟩ := h f hf
  have ha := ae_eq_of_distrib_eq he
  have hm := (Lp.memLp g).ae_eq ha.symm
  have hcast : higherValue p h₂ h₃ f = g := Lp.ext ((spatialValue_ae hm).trans ha)
  rw [higherSize,hcast]
  exact ⟨ha,hg⟩

theorem timeExponent_pos (p : ℝ) (h₂ : 2 ≤ p) : 0 < ENNReal.ofReal p :=
  two_pos.trans_le (time_two_le p h₂)

variable {v : TenPath p h₂ h₃}

theorem ten_ae_point (hv : InTenBesov p h₂ h₃ v μ) :
    ∀ᵐ t ∂μ, spaceSize p h₂ h₃ (v t) < ⊤ :=
  timeBesov_ae_lt_top (timeExponent_pos p h₂).ne' hv.2

theorem ten_path_memLp (hv : InTenBesov p h₂ h₃ v μ) : MemLp v (ENNReal.ofReal p) μ :=
  memLp_of_timeBesov (ten_s_pos p h₂ h₃) (timeExponent_pos p h₂) hv

theorem higher_meas (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (higherValue p h₂ h₃ ∘ v) μ :=
  spatialValue_meas (eRho1_ne_top p h₂ h₃) hv

theorem higher_size_meas (hv : AEStronglyMeasurable v μ) :
    AEMeasurable (fun t ↦ higherSize p h₂ h₃ (v t)) μ :=
  aemeasurable_lpBesov (1/6) (eRho1_ne_top p h₂ h₃) (higher_meas p h₂ h₃ hv)

end Strauss.Ten
