module

public import Strauss.Ten.PowerBesov

/-! The unsquared estimate (5.5) for the indices used in Theorem 1.2. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

theorem ten_power_lp :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (v : SpatialLp 10 (eRho0 p h₂ h₃)) (u : SpatialLp 10 (eRho1 p h₂ h₃)),
      AEReal (⇑v) → (v : 𝓢'(Space 10, ℂ)) = (u : 𝓢'(Space 10, ℂ)) →
      lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) v < ⊤ →
      lpBesov (1/6) (eRho1_ne_top p h₂ h₃) u < ⊤ →
      ∃ hm : MemLp (powerValue p ∘ ⇑v) 2 volume, MemHs (s p h₂ h₃) (hm.toLp _) ∧
        eHsNorm (s p h₂ h₃) (hm.toLp _) ≤ C *
          (lpBesov (1/6) (eRho1_ne_top p h₂ h₃) u ^ (p-1) *
           lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) v) := by
  obtain ⟨he,hγ,hs,hs',hsp⟩ := ten_power_indices p h₂ h₃
  exact power_besov (n := 9) (eRho0_gt p h₂ h₃) (eRho1_gt p h₂ h₃)
    (eRho0_ne_top p h₂ h₃) (eRho1_ne_top p h₂ h₃)
    (one_lt_two.trans_le h₂) he hγ (by norm_num) hs hs' hsp

/-- Positive Besov order supplies the initial Lᵖ representative by `MemBesov.exists_lp`.
The Lᵖ representative at the second exponent is obtained inside the proof. -/
theorem powerProduct :
    ∃ C : ℝ, 0 < C ∧ ∀ v : SpatialLp 10 (eRho0 p h₂ h₃), AEReal (⇑v) →
      MemBesov (s p h₂ h₃) (eRho0 p h₂ h₃) (v : 𝓢'(Space 10, ℂ)) →
      MemBesov (1/6) (eRho1 p h₂ h₃) (v : 𝓢'(Space 10, ℂ)) →
      ∃ u : SpatialLp 10 (eRho1 p h₂ h₃), v =ᵐ[volume] u ∧
        ∃ hm : MemLp (powerValue p ∘ ⇑v) 2 volume, MemHs (s p h₂ h₃) (hm.toLp _) ∧
          hsNorm (s p h₂ h₃) (hm.toLp _) ≤
            C * (lpBesov (1/6) (eRho1_ne_top p h₂ h₃) u).toReal ^ (p-1) *
              (lpBesov (s p h₂ h₃) (eRho0_ne_top p h₂ h₃) v).toReal := by
  obtain ⟨A,hA,h⟩ := ten_power_lp p h₂ h₃
  refine ⟨A.toReal + 1,by positivity, fun v hv h₀ h₁ ↦ ?_⟩
  obtain ⟨u,he⟩ := h₁.exists_lp (by norm_num : (0:ℝ) < 1/6)
  rw [he] at h₁
  have hv' := (memBesov_lp_iff_norm _ (eRho0_ne_top p h₂ h₃) _).mp h₀
  have hu := (memBesov_lp_iff_norm _ (eRho1_ne_top p h₂ h₃) _).mp h₁
  obtain ⟨hm,hH,hn⟩ := h v u hv he hv' hu
  refine ⟨u,ae_eq_of_distrib_eq he,hm,hH,?_⟩
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top hA (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (show 0 ≤ p-1 by linarith) hu.ne) hv'.ne)) hn
  rw [eHsNorm_toReal, ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← mul_assoc] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
    ENNReal.toReal_nonneg)

end Strauss.Ten
