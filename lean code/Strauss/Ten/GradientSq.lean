module

public import Strauss.Ten.HsNorm

/-! The homogeneous energy on the right of the free Strichartz estimate in §5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped LineDeriv

namespace Strauss.Ten
open Strauss.Free



variable {n : ℕ} {f : L2 n}

def angularDeriv (v η : Space n) : ℂ :=
  (2 * Real.pi * Complex.I) * (inner ℝ η v : ℂ)

theorem angularDeriv_growth (v : Space n) : (angularDeriv v).HasTemperateGrowth := by
  unfold angularDeriv
  fun_prop

theorem angularDeriv_norm (v η : Space n) :
    ‖angularDeriv v η‖ = ‖inner ℝ (xi η) v‖ := by
  rw [angularDeriv,xi,real_inner_smul_left,← Complex.norm_real,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_ofNat]
  simp only [norm_mul,Complex.norm_I,mul_one]

theorem angularDeriv_mem (hf : MemHs 1 f) (v : Space n) :
    MemLp (fun η ↦ angularDeriv v η * (𝓕 f : L2 n) η) 2 volume := by
  unfold MemHs at hf
  refine MemLp.of_le_mul (c := ‖v‖) hf ((angularDeriv_growth v).1.continuous.aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable _)) (.of_forall fun η ↦ ?_)
  rw [norm_mul,angularDeriv_norm,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (weight_pos _ _).le,← mul_assoc,mul_comm ‖v‖]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (norm_xi_le_weight_one η) (norm_nonneg _))) (norm_nonneg _)

def hOneDeriv (hf : MemHs 1 f) (v : Space n) : L2 n :=
  𝓕⁻ ((angularDeriv_mem hf v).toLp _)

theorem hOneDeriv_fourier (hf : MemHs 1 f) (v : Space n) :
    𝓕 (hOneDeriv hf v) =ᵐ[volume] fun η ↦ angularDeriv v η * (𝓕 f : L2 n) η := by
  rw [hOneDeriv,fourier_fourierInv_eq]
  exact (angularDeriv_mem hf v).coeFn_toLp

theorem hOneDeriv_distr (hf : MemHs 1 f) (v : Space n) :
    ∂_{v} (f : 𝓢'(Space n, ℂ)) = (hOneDeriv hf v : 𝓢'(Space n, ℂ)) := by
  have he : angularDeriv v = (2 * Real.pi * Complex.I) •
      fun η : Space n ↦ (inner ℝ η v : ℂ) := rfl
  rw [← Rd.fourierMultiplierCLM_toTemperedDistribution_eq (angularDeriv_growth v)
    (hOneDeriv_fourier hf v),he,TemperedDistribution.lineDeriv_eq_fourierMultiplierCLM,
    TemperedDistribution.fourierMultiplierCLM_smul (by fun_prop)]
  rfl

def gradientSq (f : L2 n) : ℝ≥0∞ :=
  ∫⁻ η, ENNReal.ofReal (‖xi η‖ ^ 2) * ‖(𝓕 f : L2 n) η‖ₑ ^ 2

theorem gradientSq_le (f : L2 n) : gradientSq f ≤ eHsSq 1 f :=
  lintegral_mono fun η ↦ mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (norm_nonneg _) (norm_xi_le_weight_one η) 2)) _

theorem gradientSq_ne_top (hf : MemHs 1 f) : gradientSq f ≠ ⊤ :=
  ne_top_of_le_ne_top ((eHsSq_lt_top_iff 1 f).mpr hf).ne (gradientSq_le f)

theorem hOneDeriv_sq (hf : MemHs 1 f) (v : Space n) :
    ‖hOneDeriv hf v‖ₑ ^ 2 =
      ∫⁻ η, ENNReal.ofReal (inner ℝ (xi η) v ^ 2) * ‖(𝓕 f : L2 n) η‖ₑ ^ 2 := by
  simpa only [angularDeriv_norm,Real.norm_eq_abs,sq_abs] using
    Rd.enorm_sq_eq_lintegral_of_fourier_ae_eq (w := angularDeriv v) (hOneDeriv_fourier hf v)

theorem gradientSq_eq (hf : MemHs 1 f) (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    gradientSq f = ∑ i, ‖hOneDeriv hf (b i)‖ₑ ^ 2 := by
  have hm (i : Fin n) : AEMeasurable
      (fun η ↦ ENNReal.ofReal (inner ℝ (xi η) (b i) ^ 2) * ‖(𝓕 f : L2 n) η‖ₑ ^ 2) volume := by
    have hc : Continuous (fun η ↦ inner ℝ (xi η) (b i) ^ 2) := by unfold xi; fun_prop
    exact hc.measurable.ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable _).eNorm.pow_const _)
  simp_rw [hOneDeriv_sq]
  rw [← lintegral_finsetSum' _ fun i _ ↦ hm i,gradientSq]
  refine lintegral_congr fun η ↦ ?_
  rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    b.sum_sq_inner_left]

end Strauss.Ten
