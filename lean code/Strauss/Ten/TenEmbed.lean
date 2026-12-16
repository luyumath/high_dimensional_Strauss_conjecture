module

public import Strauss.Ten.BesovGain
public import Strauss.Ten.PowerReal

/-! The three spatial terms of (5.10) with γ = 1/6. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem ten_loss :
    ((10:ℕ):ℝ) * ((eRho0 p h₂ h₃).toReal⁻¹ - (eRho1 p h₂ h₃).toReal⁻¹) =
      s p h₂ h₃ - 1/6 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,he,_⟩ := tenIndices p h₂ h₃
  simpa only [Nat.cast_ofNat, toReal_eRho0, toReal_eRho1, one_div] using he

theorem ten_embed :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpatialLp 10 (eRho0 p h₂ h₃),
      lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) f < ⊤ →
      ∃ g : SpatialLp 10 (eRho1 p h₂ h₃),
        (f : 𝓢'(Space 10, ℂ)) = (g : 𝓢'(Space 10, ℂ)) ∧
        lpBesov (1/6) (eRho1_ne_top p h₂ h₃) g + ‖g‖ₑ + ‖f‖ₑ ≤
          ENNReal.ofReal C * lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) f := by
  have hγ : (0:ℝ) < 1/6 := by norm_num
  have hs := two_pos.trans_le (ten_power_indices p h₂ h₃).2.2.1
  obtain ⟨A,hA,h⟩ := lpBesov_bernstein (eRho_lt p h₂ h₃).le (eRho0_ne_top p h₂ h₃)
    (eRho1_ne_top p h₂ h₃) (ten_loss p h₂ h₃) hγ
  have hu := embedConst_pos hγ
  have hv := embedConst_pos hs
  refine ⟨A + embedConst (1/6) * A + embedConst (s p h₂ h₃),by positivity,fun f hf ↦ ?_⟩
  obtain ⟨g,he,hg⟩ := h f hf
  have hg' := hg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)
  refine ⟨g,he,?_⟩
  rw [ENNReal.ofReal_add (by positivity) hv.le, ENNReal.ofReal_add hA.le (mul_pos hu hA).le,
    ENNReal.ofReal_mul hu.le, add_mul, add_mul, mul_assoc]
  exact add_le_add (add_le_add hg ((lpBesov_self hγ _ g hg').trans
    (mul_le_mul_right hg _))) (lpBesov_self hs _ f hf)

end Strauss.Ten
