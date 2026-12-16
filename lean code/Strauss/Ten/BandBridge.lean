module

public import Strauss.Ten.BandWave

/-! Distributional support and the spatial summation estimate on L² representatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Distribution Set

namespace Strauss.Ten
open Strauss.Free



theorem shell_closed (j w : ℤ) : IsClosed (shell j w) :=
  (isClosed_le continuous_const continuous_norm_xi).inter
    (isClosed_le continuous_norm_xi continuous_const)

theorem Located.inBand {j : ℤ} {f : L2 10} (hf : Located j 1 f) :
    InBand j (f : 𝓢'(Space 10, ℂ)) := by
  rw [InBand,Lp.fourier_toTemperedDistribution_eq]
  have hv : IsVanishingOn ((𝓕 f : L2 10) : 𝓢'(Space 10, ℂ)) (shell j 1)ᶜ := by
    intro φ hφ
    rw [Lp.toTemperedDistribution_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [hf] with η hη
    rcases eq_or_ne (𝓕 f η) 0 with hz|hz
    · rw [hz,smul_zero,Pi.zero_apply]
    have he : φ η = 0 := by
      by_contra he
      exact (hφ (subset_tsupport (⇑φ) he)) (hη hz)
    rw [he,zero_smul,Pi.zero_apply]
  intro η hη
  by_contra h
  exact disjoint_left.mp (hv.disjoint_dsupport (shell_closed j 1).isOpen_compl) h hη

theorem Located.wave {j : ℤ} {h k : L2 10} (hh : Located j 1 h) (hk : Located j 1 k) (t : ℝ) :
    Located j 1 (Strauss.Free.wave t h k) := by
  filter_upwards [hh,hk,fourier_wave t h k] with η h₁ h₂ he
  intro hu
  by_contra hn
  have he₁ := not_ne_iff.mp (mt h₁ hn)
  have he₂ := not_ne_iff.mp (mt h₂ hn)
  apply hu
  rw [he,he₁,he₂,smul_zero,smul_zero,zero_add]

theorem bands_eNorm {r : ℝ≥0∞} [Fact (1 ≤ r)] (h₂ : 2 ≤ r) (h₄ : r ≤ 4)
    (s : Finset ℤ) (g : ℤ → SpatialLp 10 r) (hg : ∀ j ∈ s, InBand j (g j : 𝓢'(Space 10, ℂ))) :
    ‖∑ j ∈ s, g j‖ₑ ≤ ENNReal.ofReal bandConstant * (∑ j ∈ s, ‖g j‖ₑ^2) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.ofReal_le_ofReal (bands_uniform h₂ h₄ s g hg)
  rw [ofReal_norm,ENNReal.ofReal_mul bandConstant_pos.le,Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg (s := s) fun j _ ↦ sq_nonneg ‖g j‖) (by norm_num : 0 ≤ (1 / 2 : ℝ)),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at h
  simpa only [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm] using h

theorem bands_spatial {r : ℝ≥0∞} [Fact (1 ≤ r)] (h₂ : 2 ≤ r) (h₄ : r ≤ 4)
    (s : Finset ℤ) (f : ℤ → L2 10) (hf : ∀ j, Located j 1 (f j))
    (hm : ∀ j, MemLp (f j) r volume) :
    eLpNorm (∑ j ∈ s, f j : L2 10) r volume ≤ ENNReal.ofReal bandConstant *
      (∑ j ∈ s, eLpNorm (f j) r volume ^ 2) ^ (1 / 2 : ℝ) := by
  let g (j : ℤ) : SpatialLp 10 r := (hm j).toLp (f j)
  have he (j : ℤ) : g j =ᵐ[volume] f j := (hm j).coeFn_toLp
  have hg (j : ℤ) (_ : j ∈ s) : InBand j (g j : 𝓢'(Space 10, ℂ)) := by
    rw [Rd.toTemperedDistribution_eq_of_ae_eq (he j)]
    exact (hf j).inBand
  have hs : (∑ j ∈ s, g j : SpatialLp 10 r) =ᵐ[volume] (∑ j ∈ s, f j : L2 10) :=
    (Lp.coeFn_finsetSum s g).trans ((eventuallyEq_sum fun j _ ↦ he j).trans
      (Lp.coeFn_finsetSum s f).symm)
  have h := bands_eNorm h₂ h₄ s g hg
  simp only [Lp.eNorm_def,eLpNorm_congr_ae hs,eLpNorm_congr_ae (he _)] at h
  exact h

end Strauss.Ten
