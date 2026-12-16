module

public import Strauss.Ten.PairMass

/-! A uniform interval length for a fixed pair of solutions, by absolute continuity of the integral. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

def closedTime (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

theorem closedTime_forward {a b : ℝ} (ha : 0 ≤ a) : closedTime a b ≤ forwardTime :=
  Measure.restrict_mono (show Icc a b ⊆ Ici 0 from fun _ hx ↦ ha.trans hx.1) le_rfl

theorem closedTime_mono {a b c d : ℝ} (ha : c ≤ a) (hb : b ≤ d) :
    closedTime a b ≤ closedTime c d := Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3) {μ ν : Measure ℝ}

variable {v w : TenPath p h₂ h₃}

variable {a b t T δ : ℝ} {h k : L2 10}

theorem integral_path_mono (hv : IsIntegralPath p h₂ h₃ h k v ν) (hμ : μ ≤ ν) :
    IsIntegralPath p h₂ h₃ h k v μ :=
  ⟨memTimeBesov_mono hv.1 hμ,realPath_mono hv.2.1 hμ,(ae_mono hμ) hv.2.2⟩

theorem exists_mass_threshold :
    ∃ δ : ℝ, 0 < δ ∧ p * tenC₀ p h₂ h₃ * (2 * δ ^ (1/p)) ^ (p-1) ≤ 1/2 := by
  have hp := two_pos.trans_le h₂
  have hc := tenC₀_pos p h₂ h₃
  have hD := radiusLimit_pos p hc hp hp
  refine ⟨radiusLimit p (tenC₀ p h₂ h₃) p p ^ p,Real.rpow_pos_of_pos hD _,?_⟩
  rw [one_div,Real.rpow_rpow_inv hD.le hp.ne',mul_comm p (tenC₀ p h₂ h₃)]
  exact (contraction_radius_bounds (one_lt_two.trans_le h₂) hc hp hp hD.le le_rfl).2

theorem exists_short_length (hδ : 0 < δ)
    (hv : InTenBesov p h₂ h₃ v (closedTime 0 T)) (hw : InTenBesov p h₂ h₃ w (closedTime 0 T)) :
    ∃ ℓ : ℝ, 0 < ℓ ∧ ∀ a b : ℝ, 0 ≤ a → b ≤ T → b-a < ℓ →
      ∫⁻ t, pairMass p h₂ h₃ v w t ∂closedTime a b ≤ ENNReal.ofReal δ := by
  obtain ⟨d,hd,h⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (pairMass_integrable p h₂ h₃ hv hw).2 (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨ℓ,_,hl,hl'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hd
  refine ⟨ℓ,ENNReal.ofReal_pos.mp hl,fun a b ha hb hab ↦ ?_⟩
  have hs : closedTime 0 T (Icc a b) < d := by
    refine ((Measure.restrict_le_self (μ := volume) (s := Icc 0 T)) (Icc a b)).trans_lt ?_
    rw [Real.volume_Icc]
    exact (ENNReal.ofReal_le_ofReal hab.le).trans_lt hl'
  have h' := h (Icc a b) hs
  rw [closedTime,Measure.restrict_restrict_of_subset (Icc_subset_Icc ha hb)] at h'
  exact h'.le

end Strauss.Ten
