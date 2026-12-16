module

public import Strauss.Free.Symbols
public import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polynomial bounds for every derivative of the wave multipliers, Lemma 2.A1 (1). -/

public section
open Function Metric
open scoped ContDiff

namespace Strauss.Free
variable {n : ℕ}

/-- Above one, the derivatives of both powers needed for the high-frequency
formula are bounded by a constant times the argument. -/
private theorem growth_power {b : Space n → ℝ} (hb : HasTemperateGrowth b)
    (h : ∀ x, 1 ≤ b x) {r : ℝ} (hr : r ≤ 1) :
    HasTemperateGrowth (fun x ↦ b x ^ r) := by
  have h₁ : Set.range b ⊆ Set.Ici 1 := by rintro _ ⟨x, rfl⟩; exact h x
  have h₂ : ContDiffOn ℝ ∞ (fun x : ℝ ↦ x ^ r) (Set.Ici 1) :=
    contDiffOn_fun_id.rpow_const_of_ne fun x hx ↦ (zero_lt_one.trans_le hx).ne'
  refine HasTemperateGrowth.comp' h₁ (uniqueDiffOn_Ici 1) h₂ ?_ hb
  intro N
  refine ⟨1, ∑ j ∈ Finset.range (N + 1), ‖Polynomial.eval r (descPochhammer ℝ j)‖,
    by positivity, ?_⟩
  intro j hj x hx
  have hx₁ : 1 ≤ x := hx
  have hpos := zero_lt_one.trans_le hx₁
  have hc : ContDiffAt ℝ j (fun x ↦ x ^ r) x :=
    Real.contDiffAt_rpow_const (Or.inl hpos.ne')
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 1) hc hx, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, norm_mul, pow_one]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · exact Finset.single_le_sum (f := fun i ↦ ‖Polynomial.eval r (descPochhammer ℝ i)‖)
      (fun i _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.norm_of_nonneg hpos.le]
    calc
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx₁
        ((sub_le_self _ (Nat.cast_nonneg _)).trans hr)
      _ ≤ _ := by rw [Real.rpow_one]; exact le_add_of_nonneg_left zero_le_one

private theorem growth_of_eq_outside {f g : Space n → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : HasTemperateGrowth g) (he : ∀ x, 2 < ‖x‖ → f x = g x) :
    HasTemperateGrowth f := by
  have h : HasCompactSupport (f - g) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 2) fun x hx ↦ ?_
    exact sub_eq_zero.mpr (he x (lt_of_not_ge (fun h ↦ hx (mem_closedBall_zero_iff.mpr h))))
  simpa only [sub_add_cancel] using (h.hasTemperateGrowth (hf.sub hg.1)).add hg

private theorem growth_radial :
    HasTemperateGrowth (fun x : Space n ↦ Real.cos ‖x‖) ∧
    HasTemperateGrowth (fun x : Space n ↦ Real.sinc ‖x‖) := by
  let χ : ContDiffBump (0 : Space n) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let b := fun x : Space n ↦ ‖x‖ ^ 2 + χ x
  have hb : HasTemperateGrowth b :=
    (hasTemperateGrowth_norm_sq _).add (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff)
  have h1 (x : Space n) : 1 ≤ b x := by
    unfold b
    rcases le_total ‖x‖ 1 with hx | hx
    · rw [χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hx)]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · exact (one_le_pow₀ hx).trans (le_add_of_nonneg_right χ.nonneg)
  have he (x : Space n) (hx : 2 < ‖x‖) : b x ^ (1 / 2 : ℝ) = ‖x‖ := by
    have hχ : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
    simp only [b, hχ, add_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]
  have hp := growth_power hb h1 (r := 1 / 2) (by norm_num)
  constructor
  · refine growth_of_eq_outside ?_ (Real.hasTemperateGrowth_cos.comp hp) ?_
    · simpa only [Function.comp_def, TauCeti.cosSqrt_sq] using
        (TauCeti.contDiff_cosSqrt (n := ∞)).comp (contDiff_norm_sq ℝ (E := Space n))
    · intro x hx
      rw [Function.comp_apply, he x hx]
  · have hm := growth_power hb h1 (r := -(1 / 2)) (by norm_num)
    refine growth_of_eq_outside ?_ ((Real.hasTemperateGrowth_sin.comp hp).mul hm) ?_
    · have hd : ContDiff ℝ ∞ (deriv TauCeti.cosSqrt) :=
        (contDiff_infty_iff_deriv.mp TauCeti.contDiff_cosSqrt).2
      simp_rw [sinc_eq_deriv_cosSqrt]
      exact contDiff_const.mul (hd.comp (contDiff_norm_sq ℝ))
    · intro x hx
      rw [Pi.mul_apply, Function.comp_apply, Real.rpow_neg (zero_le_one.trans (h1 x)),
        he x hx, Real.sinc_of_ne_zero (by linarith), div_eq_mul_inv]

theorem growth_xi : HasTemperateGrowth (xi (n := n)) :=
  (HasTemperateGrowth.const (2 * Real.pi)).smul HasTemperateGrowth.id'

/-- Joint bounds in time and frequency. In particular they apply through η = 0. -/
theorem growth_multipliers :
    HasTemperateGrowth (fun z : ℝ × Space n ↦ cosine z.1 z.2) ∧
    HasTemperateGrowth (fun z : ℝ × Space n ↦ sine z.1 z.2) := by
  have ht := (ContinuousLinearMap.fst ℝ ℝ (Space n)).hasTemperateGrowth
  have hη := (ContinuousLinearMap.snd ℝ ℝ (Space n)).hasTemperateGrowth
  have h : HasTemperateGrowth (fun z : ℝ × Space n ↦ z.1 • xi z.2) :=
    ht.smul (growth_xi.comp hη)
  have he (z : ℝ × Space n) : ‖z.1 • xi z.2‖ = |z.1 * ‖xi z.2‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_norm]
  have hs (u : ℝ) : Real.sinc |u| = Real.sinc u := by
    rcases le_total 0 u with hu | hu
    · rw [abs_of_nonneg hu]
    · rw [abs_of_nonpos hu, Real.sinc_neg]
  constructor
  · simpa only [comp_def, he, Real.cos_abs, cosine] using growth_radial.1.comp h
  · have hp : HasTemperateGrowth (fun z : ℝ × Space n ↦ z.1 * Real.sinc ‖z.1 • xi z.2‖) :=
      ht.mul (growth_radial.2.comp h)
    simpa only [he, hs, sine] using hp

/-- Bounds uniform in a bounded time interval, measured in manuscript frequency. -/
theorem growth_on_time_interval {m : ℝ × Space n → ℝ} (hm : HasTemperateGrowth m)
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j ≤ N, ∀ t : ℝ, |t| ≤ T → ∀ η : Space n,
      ‖iteratedFDeriv ℝ j m (t, η)‖ ≤ C * (1 + ‖xi η‖) ^ k := by
  obtain ⟨k, C, hC, h⟩ := hm.norm_iteratedFDeriv_le_uniform N
  refine ⟨k, C * (1 + T) ^ k, by positivity, fun j hj t ht η ↦ ?_⟩
  have hη : ‖η‖ ≤ ‖xi η‖ := by
    rw [norm_xi]
    exact le_mul_of_one_le_left (norm_nonneg η) (by linarith [Real.pi_gt_three])
  refine (h j hj (t, η)).trans ?_
  rw [mul_assoc, ← mul_pow, Prod.norm_def, Real.norm_eq_abs]
  have hb : max |t| ‖η‖ ≤ T + ‖xi η‖ :=
    max_le (ht.trans (le_add_of_nonneg_right (norm_nonneg _)))
      (hη.trans (le_add_of_nonneg_left hT))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by nlinarith [mul_nonneg hT (norm_nonneg (xi η))]) k) hC

theorem growth_at_time {m : ℝ × Space n → ℝ} (hm : HasTemperateGrowth m) (t : ℝ) :
    HasTemperateGrowth (fun η ↦ m (t, η)) := by
  have h : HasTemperateGrowth (fun η : Space n ↦ (t, η)) := by
    have h' := (HasTemperateGrowth.const (E := Space n) (t, (0 : Space n))).add
      (ContinuousLinearMap.inr ℝ ℝ (Space n)).hasTemperateGrowth
    simpa only [Pi.add_def, ContinuousLinearMap.inr_apply, Prod.mk_add_mk,
      add_zero, zero_add] using h'
  exact hm.comp h

end Strauss.Free
