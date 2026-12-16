module

public import Strauss.Ten.Indices
public import Strauss.Ten.PowerSmooth

/-! The spatial indices (1.7) as finite Lebesgue exponents, including the integer Sobolev order. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def eRho0 := ENNReal.ofReal (rho0 p h₂ h₃)
def eRho1 := ENNReal.ofReal (rho1 p h₂ h₃)

theorem eRho0_gt : 2 < eRho0 p h₂ h₃ := by
  have h := (tenIndices p h₂ h₃).1
  simpa only [ENNReal.ofReal_ofNat, eRho0] using
    (ENNReal.ofReal_lt_ofReal_iff (two_pos.trans h)).mpr h

theorem eRho_lt : eRho0 p h₂ h₃ < eRho1 p h₂ h₃ := by
  obtain ⟨h,h',_⟩ := tenIndices p h₂ h₃
  exact (ENNReal.ofReal_lt_ofReal_iff ((two_pos.trans h).trans h')).mpr h'

theorem eRho1_gt : 2 < eRho1 p h₂ h₃ := (eRho0_gt p h₂ h₃).trans (eRho_lt p h₂ h₃)

instance fact_eRho0 : Fact (1 ≤ eRho0 p h₂ h₃) :=
  ⟨(ENNReal.one_lt_two.trans (eRho0_gt p h₂ h₃)).le⟩

instance fact_eRho1 : Fact (1 ≤ eRho1 p h₂ h₃) :=
  ⟨(ENNReal.one_lt_two.trans (eRho1_gt p h₂ h₃)).le⟩

theorem eRho0_ne_top : eRho0 p h₂ h₃ ≠ ⊤ := ENNReal.ofReal_ne_top
theorem eRho1_ne_top : eRho1 p h₂ h₃ ≠ ⊤ := ENNReal.ofReal_ne_top

theorem toReal_eRho0 : (eRho0 p h₂ h₃).toReal = rho0 p h₂ h₃ :=
  ENNReal.toReal_ofReal (two_pos.trans (tenIndices p h₂ h₃).1).le

theorem toReal_eRho1 : (eRho1 p h₂ h₃).toReal = rho1 p h₂ h₃ :=
  ENNReal.toReal_ofReal ((two_pos.trans (tenIndices p h₂ h₃).1).trans
    (tenIndices p h₂ h₃).2.1).le

theorem ten_power_indices :
    (p-1) / (eRho1 p h₂ h₃).toReal + 1 / (eRho0 p h₂ h₃).toReal = 1/2 ∧
    (eRho1 p h₂ h₃).toReal⁻¹ < 1/6 ∧
    2 ≤ s p h₂ h₃ ∧ s p h₂ h₃ < 4 ∧ s p h₂ h₃ < p+1/2 := by
  obtain ⟨_,_,he,hγ,hl,_,_,_,hs,_⟩ := tenIndices p h₂ h₃
  rw [toReal_eRho0, toReal_eRho1]
  rw [one_div (rho1 _ _ _)] at hγ
  exact ⟨he,hγ,by linarith,lt_min_iff.mp hs⟩

theorem ten_power_smooth :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : 𝓢(Space 10, ℂ), RealValued (⇑v) →
      ∃ hm : MemLp (powerValue p ∘ ⇑v) 2 volume, MemHs (s p h₂ h₃) (hm.toLp _) ∧
        eHsSq (s p h₂ h₃) (hm.toLp _) ≤ C *
          (smoothBesov (1/6) (eRho1 p h₂ h₃) v ^ (p-1) *
           smoothBesov (s p h₂ h₃) (eRho0 p h₂ h₃) v) ^ 2 := by
  obtain ⟨he,hγ,hs,hs',hsp⟩ := ten_power_indices p h₂ h₃
  exact power_smooth (n := 9) (eRho0_gt p h₂ h₃) (eRho1_gt p h₂ h₃)
    (eRho0_ne_top p h₂ h₃) (eRho1_ne_top p h₂ h₃)
    (one_lt_two.trans_le h₂) he hγ (by norm_num) hs hs' hsp

end Strauss.Ten
