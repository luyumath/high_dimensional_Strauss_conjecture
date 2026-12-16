module

public import Strauss.Ten.HsNorm
public import Strauss.Ten.Vendor.TauCompat.Analysis.Sobolev.BesselPotential.Schwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Compact smooth approximation in the angular Sobolev norm through the Bessel-potential isometry. -/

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

/-- The standard (unscaled) Bessel weight used by the density theorem. -/
def besselImage (s : ℝ) (u : 𝓢(V, ℂ)) : FourierL2 V :=
  𝓕 (SchwartzMap.toBesselPotentialSpaceCLM s 2 u).toLp

theorem besselImage_ae (s : ℝ) (u : 𝓢(V, ℂ)) :
    ⇑(besselImage s u) =ᵐ[volume] fun η ↦ (Rd.besselWeight s η : ℂ) * 𝓕 u η := by
  rw [besselImage, SchwartzMap.fourier_toLp_toBesselPotentialSpaceCLM]
  let v := SchwartzMap.smulLeftCLM ℂ (fun η : V ↦ (Rd.besselWeight s η : ℂ)) (𝓕 u)
  refine (v.coeFn_toLp 2).trans (.of_forall fun η ↦ ?_)
  exact SchwartzMap.smulLeftCLM_apply_apply (Rd.hasTemperateGrowth_besselWeight s) (𝓕 u) η

theorem dense_besselImage (s : ℝ) :
    Dense ((besselImage (V := V) s) '' {u : 𝓢(V, ℂ) | HasCompactSupport (⇑u)}) := by
  let L := BesselPotentialSpace.toLpₗᵢ V ℂ s 2
  let F := Lp.fourierTransformₗᵢ V ℂ
  let T := SchwartzMap.toBesselPotentialSpaceCLM (E := V) (F := ℂ) s 2
  have hT : DenseRange T := SchwartzMap.denseRange_toBesselPotentialSpaceCLM s (by norm_num)
  have hL := L.surjective.denseRange.comp hT L.continuous
  have hF := F.surjective.denseRange.comp hL F.continuous
  have he : besselImage (V := V) s = (⇑F ∘ ⇑L ∘ ⇑T) := by
    funext u
    simp only [besselImage, Function.comp_apply, T, L, BesselPotentialSpace.toLpₗᵢ_apply]
    rfl
  rw [he]
  exact hF.dense_image (F.continuous.comp (L.continuous.comp T.continuous))
    SchwartzMap.dense_hasCompactSupport

theorem unscaled_memLp (hs : 0 ≤ s) (hf : MemHs s f) :
    MemLp (fun η ↦ (Rd.besselWeight s η : ℂ) * (𝓕 f : FourierL2 V) η) 2 volume := by
  refine Rd.memLp_besselWeight_mul_fourier s f (lt_of_le_of_lt ?_
    ((eHsSq_lt_top_iff s f).mpr hf))
  refine lintegral_mono fun η ↦ mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_pow (Rd.besselWeight_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (Rd.besselWeight_nonneg _ _)
    (weight_comparison hs η).1 2)

theorem hsNorm_approx_le (hs : 0 ≤ s) (hf : MemHs s f) (u : 𝓢(V, ℂ)) :
    hsNorm s (u.toLp 2 volume - f) ≤ (2 * Real.pi)^s *
      ‖besselImage s u - (unscaled_memLp hs hf).toLp _‖ := by
  rw [hsNorm_sub (memHs_schwartz hs u) hf]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (hsLift (memHs_schwartz hs u)) (hsLift hf),
    hsLift_ae (memHs_schwartz hs u), hsLift_ae hf,
    (𝓕 u).coeFn_toLp 2, Lp.coeFn_sub (besselImage s u) ((unscaled_memLp hs hf).toLp _),
    besselImage_ae s u, (unscaled_memLp hs hf).coeFn_toLp]
    with η h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁, Pi.sub_apply, h₂, h₃, SchwartzMap.toLp_fourier_eq, h₄, h₅, Pi.sub_apply,
    h₆, h₇, ← mul_sub, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ _).le, Real.norm_of_nonneg (Rd.besselWeight_nonneg _ _),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weight_comparison hs η).2 (norm_nonneg _)

theorem exists_compact_hs_approx (hs : 0 ≤ s) (hf : MemHs s f) :
    ∃ u : ℕ → 𝓢(V, ℂ), (∀ j, HasCompactSupport (⇑(u j))) ∧
      Tendsto (fun j ↦ hsNorm s ((u j).toLp 2 volume - f)) atTop (𝓝 0) := by
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    (dense_besselImage s ((unscaled_memLp hs hf).toLp _))
  choose u hc he using hv
  refine ⟨u,hc,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero] at ht
  have hlim := ht.const_mul ((2 * Real.pi)^s)
  rw [mul_zero] at hlim
  refine squeeze_zero (fun _ ↦ hsNorm_nonneg _ _) (fun j ↦ ?_) hlim
  rw [← he j]
  exact hsNorm_approx_le hs hf (u j)

end Strauss.Ten
