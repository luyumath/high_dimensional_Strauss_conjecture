module

public import Strauss.Ten.HsReal

/-! Real compactly supported smooth approximation in Hˢ. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {s : ℝ} {f g : FourierL2 V}

theorem lpRe_schwartz_eq (u : 𝓢(V, ℂ)) :
    lpRe (u.toLp 2 volume) =
      (u.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM)).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [lpRe_ae (u.toLp 2 volume), u.coeFn_toLp 2,
    (u.postcompCLM (Complex.ofRealCLM ∘L Complex.reCLM)).coeFn_toLp 2] with x h h₁ h₂
  rw [h, h₁, h₂]
  rfl

theorem eHsSq_lpRe_le (hs : 0 ≤ s) (hf : MemHs s f) :
    eHsSq s (lpRe f) ≤ eHsSq s f := by
  obtain ⟨u,_,hu⟩ := exists_compact_hs_approx hs hf
  have hm (i : ℕ) := memHs_schwartz hs (u i)
  have ht := tendsto_L2_of_hsNorm hs hm hf hu
  have hlim := ENNReal.tendsto_ofReal ((tendsto_hsNorm hm hf hu).pow 2)
  rw [ofReal_hsNorm_sq hf] at hlim
  refine eHsSq_fatou s (lpRe.continuous.continuousAt.tendsto.comp ht) hlim (fun i ↦ ?_)
  have hp : MemHs s (lpRe ((u i).toLp 2 volume)) := by
    rw [lpRe_schwartz_eq]
    exact memHs_schwartz hs _
  change eHsSq s (lpRe ((u i).toLp 2 volume)) ≤ _
  rw [← ofReal_hsNorm_sq hp]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hsNorm_nonneg _ _)
    (hsNorm_lpRe_schwartz hs (u i)) 2)

theorem hsNorm_lpRe_le (hs : 0 ≤ s) (hf : MemHs s f) :
    hsNorm s (lpRe f) ≤ hsNorm s f :=
  Real.sqrt_le_sqrt (ENNReal.toReal_mono ((eHsSq_lt_top_iff s f).mpr hf).ne
    (eHsSq_lpRe_le hs hf))

/-- Complex L² representative of an arbitrary real square integrable function. -/
def complexL2 {w : V → ℝ} (hw : MemLp w 2 volume) : FourierL2 V :=
  (hw.ofReal (K := ℂ)).toLp _

theorem complexL2_ae {w : V → ℝ} (hw : MemLp w 2 volume) :
    ⇑(complexL2 hw) =ᵐ[volume] fun x ↦ (w x : ℂ) :=
  (hw.ofReal (K := ℂ)).coeFn_toLp

theorem lpRe_complexL2 {w : V → ℝ} (hw : MemLp w 2 volume) :
    lpRe (complexL2 hw) = complexL2 hw := by
  apply Lp.ext
  filter_upwards [lpRe_ae (complexL2 hw), complexL2_ae hw] with x h h'
  rw [h, h', Complex.ofReal_re]

theorem complexL2_congr {w v : V → ℝ} (hw : MemLp w 2 volume)
    (hv : MemLp v 2 volume) (he : w =ᵐ[volume] v) : complexL2 hw = complexL2 hv := by
  apply Lp.ext
  filter_upwards [complexL2_ae hw, complexL2_ae hv, he] with x hx hy hz
  rw [hx,hy,hz]

theorem complexL2_sub {w v : V → ℝ} (hw : MemLp w 2 volume)
    (hv : MemLp v 2 volume) : complexL2 (hw.sub hv) = complexL2 hw - complexL2 hv := by
  apply Lp.ext
  filter_upwards [complexL2_ae (hw.sub hv), complexL2_ae hw, complexL2_ae hv,
    Lp.coeFn_sub (complexL2 hw) (complexL2 hv)] with x h h₁ h₂ h₃
  rw [h, h₃, Pi.sub_apply, Pi.sub_apply, h₁, h₂, Complex.ofReal_sub]

theorem exists_real_hs_approx {w : ℝ → ℝ} (hs : 0 ≤ s) (hw : MemLp w 2 volume)
    (hf : MemHs s (complexL2 hw)) :
    ∃ v : ℕ → ℝ → ℝ, ∃ hv : ∀ j, ContDiff ℝ ∞ (v j), ∃ hc : ∀ j, HasCompactSupport (v j),
      Tendsto (fun j ↦ hsNorm s ((lineData (hv j) (hc j)).toLp 2 volume - complexL2 hw))
        atTop (𝓝 0) := by
  obtain ⟨u,hu,ht⟩ := exists_compact_hs_approx hs hf
  let v (j : ℕ) (x : ℝ) := (u j x).re
  have hv (j : ℕ) : ContDiff ℝ ∞ (v j) := Complex.reCLM.contDiff.comp ((u j).smooth ⊤)
  have hc (j : ℕ) : HasCompactSupport (v j) := (hu j).comp_left (g := Complex.re) rfl
  refine ⟨v,hv,hc,squeeze_zero (fun _ ↦ hsNorm_nonneg _ _) (fun j ↦ ?_) ht⟩
  have he : (lineData (hv j) (hc j)).toLp 2 volume = lpRe ((u j).toLp 2 volume) := by
    rw [lpRe_schwartz_eq]
    rfl
  have h := hsNorm_lpRe_le hs (memHs_sub (memHs_schwartz hs (u j)) hf)
  rwa [map_sub, lpRe_complexL2, ← he] at h

end Strauss.Ten
