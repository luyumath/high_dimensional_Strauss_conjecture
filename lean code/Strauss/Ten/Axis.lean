module

public import Strauss.Ten.Chord

/-! Comparison of the coordinate difference multiplier with the square of the Sobolev weight. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem weight_sq_eq (s : ℝ) (η : V) :
    weight s η ^ 2 = (1 + ‖(2 * Real.pi) • η‖ ^ 2) ^ s := by
  unfold weight Rd.besselWeight
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem rpow_double {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : x ^ (2 * s) = (x ^ 2) ^ s := by
  simpa only [Nat.cast_ofNat] using Real.rpow_natCast_mul hx 2 s

theorem coord_le_weight_sq {s : ℝ} (hs : 0 ≤ s) (b : OrthonormalBasis ι ℝ V) (i : ι) (η : V) :
    |coordFreq (b i) η| ^ (2 * s) ≤ weight s η ^ 2 := by
  have h : |coordFreq (b i) η| ≤ ‖(2 * Real.pi) • η‖ :=
    (abs_real_inner_le_norm _ _).trans_eq (by rw [b.norm_eq_one, one_mul])
  rw [weight_sq_eq, rpow_double (abs_nonneg _)]
  exact Real.rpow_le_rpow (sq_nonneg _)
    ((pow_le_pow_left₀ (abs_nonneg _) h 2).trans (le_add_of_nonneg_left zero_le_one)) hs

theorem max_coord [Nonempty ι] (b : OrthonormalBasis ι ℝ V) (η : V) :
    ∃ i, ‖(2 * Real.pi) • η‖ ≤ Real.sqrt (Fintype.card ι) * |coordFreq (b i) η| := by
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ |coordFreq (b j) η|)
  refine ⟨i, ?_⟩
  rw [hi]
  simpa only [coordFreq, Real.norm_eq_abs] using
    b.norm_le_card_mul_iSup_norm_inner ((2 * Real.pi) • η)

theorem weight_sq_le_coord [Nonempty ι] {s : ℝ} (hs : 0 ≤ s)
    (b : OrthonormalBasis ι ℝ V) (η : V) :
    ∃ i, weight s η ^ 2 ≤ (1 + (Fintype.card ι : ℝ)) ^ s *
      (max 1 |coordFreq (b i) η|) ^ (2 * s) := by
  obtain ⟨i, hi⟩ := max_coord b η
  have hd : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hM : 1 ≤ max 1 |coordFreq (b i) η| := le_max_left _ _
  refine ⟨i, ?_⟩
  rw [weight_sq_eq, rpow_double (zero_le_one.trans hM),
    ← Real.mul_rpow (by positivity) (sq_nonneg _), add_mul, one_mul]
  refine Real.rpow_le_rpow (by positivity) (add_le_add (one_le_pow₀ hM) ?_) hs
  have hh := pow_le_pow_left₀ (norm_nonneg _) hi 2
  rw [mul_pow, Real.sq_sqrt hd] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2) hd)

def axisFactor (s : ℝ) (b : OrthonormalBasis ι ℝ V) (η : V) : ℝ≥0∞ :=
  1 + ∑ i, phaseIntegral s (coordFreq (b i) η)

theorem phase_le_weight {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) (i : ι) (η : V) :
    phaseIntegral s (coordFreq (b i) η) ≤
      ENNReal.ofReal (phaseUpper s) * ENNReal.ofReal (weight s η ^ 2) := by
  rcases le_or_gt |coordFreq (b i) η| 1 with h | h
  · have hm : |coordFreq (b i) η| ^ 8 / (8 - 2 * s) ≤ phaseUpper s := by
      unfold phaseUpper
      refine le_trans (div_le_div_of_nonneg_right ?_ (by linarith : 0 ≤ 8 - 2 * s))
        (le_add_of_nonneg_right (by positivity))
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 8
    refine (phase_low hs' _).trans ((ENNReal.ofReal_le_ofReal hm).trans ?_)
    apply le_mul_of_one_le_right'
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (one_le_weight hs.le η))
  · rw [mul_comm]
    exact (phase_high hs hs' h).2.trans
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal (coord_le_weight_sq hs.le b i η)) _)


theorem axisFactor_le {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) (η : V) :
    axisFactor s b η ≤ ENNReal.ofReal (1 + (Fintype.card ι : ℝ) * phaseUpper s) *
      ENNReal.ofReal (weight s η ^ 2) := by
  have hc := phaseUpper_pos hs hs'
  rw [axisFactor, ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, add_mul, one_mul, mul_assoc]
  refine add_le_add ?_ ?_
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (one_le_weight hs.le η))
  · simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ _ _ (fun i _ ↦ phase_le_weight hs hs' b i η)

theorem phase_recover {s : ℝ} (hs : 0 < s) (hs' : s < 4) (ρ : ℝ) :
    ENNReal.ofReal ((max 1 |ρ|) ^ (2 * s)) ≤
      ENNReal.ofReal (1 + (phaseLower s).toReal⁻¹) * (1 + phaseIntegral s ρ) := by
  have h0 := (phaseLower_pos s).ne'
  have hfin := (phaseLower_lt_top hs').ne
  have hpos := ENNReal.toReal_pos h0 hfin
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hfin]
  rcases le_or_gt |ρ| 1 with h | h
  · rw [max_eq_left h, Real.one_rpow, ENNReal.ofReal_one]
    exact (le_self_add : (1 : ℝ≥0∞) ≤ 1 + (phaseLower s)⁻¹).trans
      (le_mul_of_one_le_right' le_self_add)
  · rw [max_eq_right h.le]
    have hp := mul_le_mul_right (phase_high hs hs' h).1 (phaseLower s)⁻¹
    rw [mul_left_comm, ENNReal.inv_mul_cancel h0 hfin, mul_one] at hp
    exact hp.trans (mul_le_mul' le_add_self le_add_self)

theorem weight_le_axisFactor [Nonempty ι] {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) (η : V) :
    ENNReal.ofReal (weight s η ^ 2) ≤ ENNReal.ofReal
      ((1 + (Fintype.card ι : ℝ)) ^ s * (1 + (phaseLower s).toReal⁻¹)) * axisFactor s b η := by
  obtain ⟨i, hi⟩ := weight_sq_le_coord hs.le b η
  refine (ENNReal.ofReal_le_ofReal hi).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
  apply mul_le_mul_right
  refine (phase_recover hs hs' _).trans (mul_le_mul_right ?_ _)
  exact add_le_add_right (Finset.single_le_sum
    (f := fun j ↦ phaseIntegral s (coordFreq (b j) η)) (fun _ _ ↦ zero_le) (Finset.mem_univ i)) _

theorem axis_compare [Nonempty ι] {s : ℝ} (hs : 0 < s) (hs' : s < 4)
    (b : OrthonormalBasis ι ℝ V) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ η : V,
      axisFactor s b η ≤ ENNReal.ofReal A * ENNReal.ofReal (weight s η ^ 2) ∧
      ENNReal.ofReal (weight s η ^ 2) ≤ ENNReal.ofReal B * axisFactor s b η := by
  have h := phaseUpper_pos hs hs'
  exact ⟨_, _, by positivity, by positivity, fun η ↦
    ⟨axisFactor_le hs hs' b η, weight_le_axisFactor hs hs' b η⟩⟩

end Strauss.Ten
