module

public import Strauss.Ten.HsDense
public import Strauss.Ten.Vendor.TauCeti.Analysis.Distribution.SchwartzSpace.Basic

/-! Real projection of Schwartz approximations in the angular norm. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open ComplexConjugate
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
variable {s : ℝ} {f g : FourierL2 V}

theorem memHs_add (hf : MemHs s f) (hg : MemHs s g) : MemHs s (f + g) := by
  unfold MemHs at *
  rw [FourierTransform.fourier_add]
  refine (hf.add hg).ae_eq ?_
  filter_upwards [Lp.coeFn_add (𝓕 f : FourierL2 V) (𝓕 g)] with η hη
  rw [Pi.add_apply, hη, Pi.add_apply, mul_add]

theorem hsLift_add (hf : MemHs s f) (hg : MemHs s g) :
    hsLift (memHs_add hf hg) = hsLift hf + hsLift hg := by
  apply Lp.ext
  filter_upwards [hsLift_ae (memHs_add hf hg), Lp.coeFn_add (hsLift hf) (hsLift hg),
    hsLift_ae hf, hsLift_ae hg, Lp.coeFn_add (𝓕 f : FourierL2 V) (𝓕 g)] with η h h' h₁ h₂ h₃
  rw [h, h', Pi.add_apply, h₁, h₂, FourierTransform.fourier_add, h₃, Pi.add_apply, mul_add]

theorem hsNorm_add_le (hf : MemHs s f) (hg : MemHs s g) :
    hsNorm s (f + g) ≤ hsNorm s f + hsNorm s g := by
  rw [hsNorm_eq (memHs_add hf hg), hsLift_add, hsNorm_eq hf, hsNorm_eq hg]
  exact norm_add_le _ _

theorem hsNorm_real_smul (s : ℝ) {a : ℝ} (ha : 0 ≤ a) (f : FourierL2 V) :
    hsNorm s ((a:ℂ) • f) = a * hsNorm s f := by
  rw [hsNorm, eHsSq_real_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  rfl

theorem fourier_conjSchwartz (u : 𝓢(V, ℂ)) (η : V) :
    𝓕 (SchwartzMap.conjCLM u) η = conj (𝓕 u (-η)) := by
  rw [← SchwartzMap.fourierInv_apply_eq_fourier_neg, SchwartzMap.fourierInv_coe,
    Rd.conj_fourierInv_apply, SchwartzMap.fourier_coe]
  rw [show ⇑(SchwartzMap.conjCLM u) = fun x ↦ conj (u x) from
    funext (SchwartzMap.conjCLM_apply u)]

theorem hsNorm_conjSchwartz (s : ℝ) (u : 𝓢(V, ℂ)) :
    hsNorm s ((SchwartzMap.conjCLM u).toLp 2 volume) = hsNorm s (u.toLp 2 volume) := by
  have he : eHsSq s ((SchwartzMap.conjCLM u).toLp 2 volume) = eHsSq s (u.toLp 2 volume) := by
    rw [eHsSq_schwartz, eHsSq_schwartz]
    conv_rhs => rw [← lintegral_neg_eq_self]
    refine lintegral_congr fun η ↦ ?_
    rw [fourier_conjSchwartz, weight_even, ← ofReal_norm (conj _), Complex.norm_conj,
      ofReal_norm]
  rw [hsNorm, hsNorm, he]

/-- The complex representative of the real part, as a real-linear projection on L². -/
def lpRe : FourierL2 V →L[ℝ] FourierL2 V :=
  (Complex.ofRealCLM ∘L Complex.reCLM).compLpL 2 volume

theorem lpRe_ae (f : FourierL2 V) :
    ⇑(lpRe f) =ᵐ[volume] fun x ↦ ((f x).re : ℂ) :=
  (Complex.ofRealCLM ∘L Complex.reCLM).coeFn_compLpL f

theorem lpRe_schwartz (u : 𝓢(V, ℂ)) :
    lpRe (u.toLp 2 volume) = (((1/2:ℝ) : ℂ)) •
      (u.toLp 2 volume + (SchwartzMap.conjCLM u).toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [lpRe_ae (u.toLp 2 volume), u.coeFn_toLp 2,
    (SchwartzMap.conjCLM u).coeFn_toLp 2,
    Lp.coeFn_add (u.toLp 2 volume) ((SchwartzMap.conjCLM u).toLp 2 volume),
    Lp.coeFn_smul ((1/2:ℝ) : ℂ) (u.toLp 2 volume + (SchwartzMap.conjCLM u).toLp 2 volume)]
    with x h h₁ h₂ h₃ h₄
  rw [h, h₄, Pi.smul_apply, h₃, Pi.add_apply, h₁, h₂, SchwartzMap.conjCLM_apply,
    smul_eq_mul, Complex.add_conj, ← Complex.ofReal_mul]
  congr 1
  ring

theorem hsNorm_lpRe_schwartz (hs : 0 ≤ s) (u : 𝓢(V, ℂ)) :
    hsNorm s (lpRe (u.toLp 2 volume)) ≤ hsNorm s (u.toLp 2 volume) := by
  rw [lpRe_schwartz, hsNorm_real_smul s (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left
    (hsNorm_add_le (memHs_schwartz hs u) (memHs_schwartz hs (SchwartzMap.conjCLM u)))
    (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [hsNorm_conjSchwartz]
  ring

end Strauss.Ten
