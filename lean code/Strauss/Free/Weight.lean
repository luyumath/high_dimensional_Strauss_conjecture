module

public import Strauss.Free.Formula
public import Strauss.Free.Vendor.FunctionSpaces.Rd.Sobolev.SobolevTwoLittlewoodPaley

/-! Angular Sobolev weights in §5.1 and the energy-data case of Lemma 2.A1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Free
variable {n : ℕ}

section Weight
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Fourier variable in the argument is η. The Sobolev weight uses ξ = 2πη. -/
def weight (s : ℝ) (η : V) : ℝ := Rd.besselWeight s ((2 * Real.pi) • η)

theorem weight_space (s : ℝ) (η : Space n) :
    weight s η = (1 + ‖xi η‖ ^ 2) ^ (s / 2) := rfl

theorem weight_pos (s : ℝ) (η : V) : 0 < weight s η := by
  unfold weight Rd.besselWeight
  positivity

theorem weight_even (s : ℝ) (η : V) : weight s (-η) = weight s η := by
  rw [weight, smul_neg, Rd.besselWeight_neg]
  rfl

theorem continuous_weight (s : ℝ) : Continuous (weight (V := V) s) := by
  unfold weight Rd.besselWeight
  exact Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)

@[simp] theorem weight_zero (η : V) : weight 0 η = 1 := by
  simp [weight, Rd.besselWeight]

theorem weight_add (s r : ℝ) (η : V) : weight (s + r) η = weight s η * weight r η := by
  unfold weight Rd.besselWeight
  rw [add_div, Real.rpow_add (by positivity)]

theorem weight_neg (s : ℝ) (η : V) : weight (-s) η = (weight s η)⁻¹ := by
  unfold weight Rd.besselWeight
  rw [neg_div, Real.rpow_neg (by positivity)]

theorem weight_mono {s r : ℝ} (hsr : s ≤ r) (η : V) : weight s η ≤ weight r η :=
  Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (div_le_div_of_nonneg_right hsr (by norm_num))

theorem one_le_weight {s : ℝ} (hs : 0 ≤ s) (η : V) : 1 ≤ weight s η :=
  (weight_zero η).symm.le.trans (weight_mono hs η)

theorem norm_xi_le_weight_one (η : Space n) : ‖xi η‖ ≤ weight 1 η :=
  Rd.norm_le_besselWeight_one (xi η)

/-- Explicit equivalence with Mathlib's unscaled Bessel weight. -/
theorem weight_comparison {s : ℝ} (hs : 0 ≤ s) (η : V) :
    Rd.besselWeight s η ≤ weight s η ∧
    weight s η ≤ (2 * Real.pi) ^ s * Rd.besselWeight s η := by
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hπ' : 1 ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ hπ
  have he : (2 * Real.pi) ^ s = ((2 * Real.pi) ^ 2) ^ (s / 2) := by
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * Real.pi)]
    congr 1
    push_cast
    ring
  unfold weight Rd.besselWeight
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi), mul_pow, he,
    ← Real.mul_rpow (by positivity) (by positivity)]
  constructor
  · exact Real.rpow_le_rpow (by positivity) (add_le_add_right
      (le_mul_of_one_le_left (sq_nonneg _) hπ') _) (by positivity)
  · rw [mul_add, mul_one]
    exact Real.rpow_le_rpow (by positivity) (add_le_add_left hπ' _) (by positivity)

end Weight

section Membership
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Membership on the L² realization used for nonnegative orders. -/
def MemHs (s : ℝ) (f : Lp ℂ 2 (volume : Measure V)) : Prop :=
  MemLp (fun η ↦ (weight s η : ℂ) * (𝓕 f : Lp ℂ 2 (volume : Measure V)) η) 2 volume

theorem memHs_iff {s : ℝ} (hs : 0 ≤ s) (f : Lp ℂ 2 (volume : Measure V)) :
    MemHs s f ↔ TemperedDistribution.MemSobolev s 2 (f : 𝓢'(V, ℂ)) := by
  rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
    Lp.fourier_toTemperedDistribution_eq]
  have hw := Rd.hasTemperateGrowth_besselWeight (V := V) s
  let g : Lp ℂ 2 (volume : Measure V) := 𝓕 f
  constructor
  · intro hf
    have hm : MemLp (fun η ↦ (Rd.besselWeight s η : ℂ) * g η) 2 volume := by
      refine MemLp.mono hf (hw.1.continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable g)) (.of_forall fun η ↦ ?_)
      change ‖(Rd.besselWeight s η : ℂ) * g η‖ ≤ ‖(weight s η : ℂ) * g η‖
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Rd.besselWeight_nonneg _ _), Real.norm_of_nonneg (weight_pos _ _).le]
      exact mul_le_mul_of_nonneg_right (weight_comparison hs η).1 (norm_nonneg _)
    exact ⟨hm.toLp _, Rd.smulLeftCLM_toTemperedDistribution_eq hw g hm⟩
  · rintro ⟨u, hu⟩
    have h : MemLp (fun η ↦ (Rd.besselWeight s η : ℂ) * g η) 2 volume :=
      (memLp_congr_ae (Rd.ae_eq_of_smulLeftCLM_eq hw (G := g) hu)).mpr (Lp.memLp u)
    have hc : Continuous (fun η : V ↦ (weight s η : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_weight _)
    refine (h.const_mul (((2 * Real.pi) ^ s : ℝ) : ℂ)).mono
      (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)) (.of_forall fun η ↦ ?_)
    rw [← mul_assoc, ← Complex.ofReal_mul, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg (weight_pos _ _).le,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (Rd.besselWeight_nonneg _ _))]
    exact mul_le_mul_of_nonneg_right (weight_comparison hs η).2 (norm_nonneg _)

theorem memHs_schwartz {s : ℝ} (hs : 0 ≤ s) (f : 𝓢(V, ℂ)) : MemHs s (f.toLp 2) := by
  rw [memHs_iff hs, Lp.toTemperedDistribution_toLp_eq]
  exact f.memSobolev

end Membership

/-- In the energy case the first datum is an H¹ element represented in L². -/
theorem freeConeEnergy (hn : 2 ≤ n) (h : {u : RealL2 n // MemHs 1 (embed u)})
    (k : RealL2 n) {R : ℝ} (hR : 0 < R)
    (hh : ∀ᵐ x ∂volume, R < ‖x‖ → h.val x = 0)
    (hk : ∀ᵐ x ∂volume, R < ‖x‖ → k x = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂volume, R + t < ‖x‖ → realEvolution t h.val k x = 0 := by
  let _ : Fact (0 < n) := ⟨by omega⟩
  exact realEvolution_zero_outside hR hh hk ht

end Strauss.Free
