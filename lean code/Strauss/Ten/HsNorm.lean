module

public import Strauss.Ten.Rescale

/-! The weighted Fourier image and the Sobolev norm for the density argument. -/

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

/-- The weighted Fourier transform as an actual element of L². -/
def hsLift (hf : MemHs s f) : FourierL2 V := MemLp.toLp _ hf

theorem hsLift_ae (hf : MemHs s f) :
    ⇑(hsLift hf) =ᵐ[volume] fun η ↦ (weight s η : ℂ) * (𝓕 f : FourierL2 V) η :=
  MemLp.coeFn_toLp hf

theorem hsLift_sq (hf : MemHs s f) :
    ‖hsLift hf‖ₑ ^ 2 = eHsSq s f := by
  rw [Rd.enorm_sq_eq_lintegral, eHsSq]
  refine lintegral_congr_ae ?_
  filter_upwards [hsLift_ae hf] with η hη
  rw [hη, eNorm_mul, mul_pow, ← ofReal_norm (weight s η : ℂ),
    ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Real norm used on members of Hˢ. For arbitrary L² inputs use the extended energy eHsSq. -/
def hsNorm (s : ℝ) (f : FourierL2 V) : ℝ := √(eHsSq s f).toReal

theorem hsNorm_nonneg (s : ℝ) (f : FourierL2 V) : 0 ≤ hsNorm s f := Real.sqrt_nonneg _

theorem hsNorm_eq (hf : MemHs s f) : hsNorm s f = ‖hsLift hf‖ := by
  rw [hsNorm, ← hsLift_sq hf, ENNReal.toReal_pow, toReal_eNorm, Real.sqrt_sq (norm_nonneg _)]

theorem ofReal_hsNorm_sq (hf : MemHs s f) :
    ENNReal.ofReal (hsNorm s f ^ 2) = eHsSq s f := by
  rw [hsNorm_eq hf, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hsLift_sq]

theorem norm_le_hsNorm (hs : 0 ≤ s) (hf : MemHs s f) : ‖f‖ ≤ hsNorm s f := by
  rw [hsNorm_eq hf, ← Lp.norm_fourier_eq f]
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hsLift_ae hf] with η hη
  rw [hη, norm_mul, Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_weight hs η)

theorem memHs_sub (hf : MemHs s f) (hg : MemHs s g) : MemHs s (f - g) := by
  unfold MemHs at *
  rw [fourier_sub]
  refine (hf.sub hg).ae_eq ?_
  filter_upwards [Lp.coeFn_sub (𝓕 f : FourierL2 V) (𝓕 g)] with η hη
  rw [Pi.sub_apply, hη, Pi.sub_apply, mul_sub]

theorem hsLift_sub (hf : MemHs s f) (hg : MemHs s g) :
    hsLift (memHs_sub hf hg) = hsLift hf - hsLift hg := by
  apply Lp.ext
  filter_upwards [hsLift_ae (memHs_sub hf hg), Lp.coeFn_sub (hsLift hf) (hsLift hg),
    hsLift_ae hf, hsLift_ae hg, Lp.coeFn_sub (𝓕 f : FourierL2 V) (𝓕 g)] with η h h' h₁ h₂ h₃
  rw [h, h', Pi.sub_apply, h₁, h₂, fourier_sub, h₃, Pi.sub_apply, mul_sub]

theorem hsNorm_sub (hf : MemHs s f) (hg : MemHs s g) :
    hsNorm s (f - g) = ‖hsLift hf - hsLift hg‖ := by
  rw [hsNorm_eq (memHs_sub hf hg), hsLift_sub]

theorem tendsto_hsLift {u : ℕ → FourierL2 V} (hu : ∀ i, MemHs s (u i))
    (hf : MemHs s f) (h : Tendsto (fun i ↦ hsNorm s (u i - f)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ hsLift (hu i)) atTop (𝓝 (hsLift hf)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [fun i ↦ hsNorm_sub (hu i) hf] using h

theorem tendsto_hsNorm {u : ℕ → FourierL2 V} (hu : ∀ i, MemHs s (u i))
    (hf : MemHs s f) (h : Tendsto (fun i ↦ hsNorm s (u i - f)) atTop (𝓝 0)) :
    Tendsto (fun i ↦ hsNorm s (u i)) atTop (𝓝 (hsNorm s f)) := by
  simp_rw [fun i ↦ hsNorm_eq (hu i), hsNorm_eq hf]
  exact (tendsto_hsLift hu hf h).norm

theorem tendsto_L2_of_hsNorm (hs : 0 ≤ s) {u : ℕ → FourierL2 V} (hu : ∀ i, MemHs s (u i))
    (hf : MemHs s f) (h : Tendsto (fun i ↦ hsNorm s (u i - f)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ norm_le_hsNorm hs (memHs_sub (hu i) hf)) h

end Strauss.Ten
