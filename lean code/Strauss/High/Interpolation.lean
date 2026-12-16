module

public import Strauss.Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The interpolation step of Section 3.5 for the nonnegative compactly supported corrections. -/

public section
open MeasureTheory Filter Set

namespace Strauss.High

variable {n : ℕ} {p η : ℝ}

/-- Conjugate exponents and the two powers to which Hölder is applied. -/
theorem mass_exponents (hp : 1 < p) (hη : 0 < η) :
    Real.HolderConjugate ((p + η - 1) / η) ((p + η - 1) / (p - 1)) ∧
    η / (p + η - 1) + (p - 1) / (p + η - 1) * (p + η) = p :=
  have h : η < p + η - 1 := by linarith only [hp]
  have hs := hη.trans h
  ⟨Real.holderConjugate_iff.mpr ⟨(one_lt_div hη).mpr h, by
    rw [inv_div, inv_div, ← add_div, div_eq_iff hs.ne']
    ring⟩, by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hs.ne']
    ring⟩

/-- On any restricted measure a positive real power of a smooth correction has
finite norm at every exponent. Only continuity and compact support are needed. -/
theorem correction_memLp {h : Space n → ℝ} (hc : Continuous h) (hk : HasCompactSupport h)
    (B : Set (Space n)) {s : ℝ} (hs : 0 < s) (r : ENNReal) :
    MemLp (fun x => h x ^ s) r (volume.restrict B) :=
  ((hc.rpow_const fun _ => Or.inr hs.le).memLp_of_hasCompactSupport
    (hk.rpow_const hs.ne')).mono_measure
      Measure.restrict_le_self

/-- The interpolation inequality holds for each ball and each fixed time. -/
theorem mass_holder (hp : 1 < p) (hη : 0 < η)
    {h : Space n → ℝ} (hc : Continuous h) (hk : HasCompactSupport h)
    (h₀ : ∀ x, 0 ≤ h x) (B : Set (Space n)) :
    (∫ x in B, h x ^ p) ≤ (∫ x in B, h x) ^ (η / (p + η - 1)) *
      (∫ x in B, h x ^ (p + η)) ^ ((p - 1) / (p + η - 1)) :=
  let a := η / (p + η - 1)
  let b := (p - 1) / (p + η - 1) * (p + η)
  have hs : 0 < p + η - 1 := sub_pos.mpr (hp.trans (lt_add_of_pos_right p hη))
  have hp₁ := sub_pos.mpr hp
  have ha : 0 < a := div_pos hη hs
  have hb : 0 < b := mul_pos (div_pos hp₁ hs) (add_pos (zero_lt_one.trans hp) hη)
  have he := mass_exponents hp hη
  have hm (x : Space n) : h x ^ a * h x ^ b = h x ^ p :=
    (Real.rpow_add_of_nonneg (h₀ x) ha.le hb.le).symm.trans (congrArg (fun v : ℝ => h x ^ v) he.2)
  have hf (x : Space n) : (h x ^ a) ^ ((p + η - 1) / η) = h x := by
    rw [← Real.rpow_mul (h₀ x), show a * ((p + η - 1) / η) = 1 by
      dsimp only [a]
      field_simp, Real.rpow_one]
  have hg (x : Space n) : (h x ^ b) ^ ((p + η - 1) / (p - 1)) = h x ^ (p + η) := by
    rw [← Real.rpow_mul (h₀ x), show b * ((p + η - 1) / (p - 1)) = p + η by
      dsimp only [b]
      field_simp]
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg he.1
    (Eventually.of_forall fun x => Real.rpow_nonneg (h₀ x) a)
    (Eventually.of_forall fun x => Real.rpow_nonneg (h₀ x) b)
    (correction_memLp hc hk B ha _) (correction_memLp hc hk B hb _)
  by simpa only [hm, hf, hg, one_div_div] using hh

/-- L, M and H are the first, p-th and (p+η)-th moments on the same ball.
In particular, strict positivity of L follows from that of M. -/
theorem reverse_mass_holder (hp : 1 < p) (hη : 0 < η)
    {L M H : ℝ} (hL : 0 ≤ L) (hM : 0 < M) (hH : 0 ≤ H)
    (hi : M ≤ L ^ (η / (p + η - 1)) * H ^ ((p - 1) / (p + η - 1))) :
    0 < L ∧ M ^ ((p + η - 1) / (p - 1)) * L ^ (-(η / (p - 1))) ≤ H :=
  have hs := sub_pos.mpr (hp.trans (lt_add_of_pos_right p hη))
  have hp₁ := sub_pos.mpr hp
  have hl : 0 < L := lt_of_le_of_ne hL fun he =>
    have h : M ≤ 0 := by simpa only [← he, Real.zero_rpow (div_pos hη hs).ne', zero_mul] using hi
    hM.not_ge h
  have ha : η / (p + η - 1) * ((p + η - 1) / (p - 1)) = η / (p - 1) := by field_simp
  have hb : (p - 1) / (p + η - 1) * ((p + η - 1) / (p - 1)) = 1 := by field_simp
  have he := Real.rpow_le_rpow hM.le hi (div_pos hs hp₁).le
  ⟨hl, by
    rw [Real.rpow_neg hL, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hl _), mul_comm H]
    rwa [Real.mul_rpow (Real.rpow_nonneg hL _) (Real.rpow_nonneg hH _),
      ← Real.rpow_mul hL, ← Real.rpow_mul hH, ha, hb, Real.rpow_one] at he⟩

/-- Insert the two local moment bounds, reversing the inequality for the negative power. -/
theorem mass_growth_bound (hp : 1 < p) (hη : 0 < η)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (j : ℕ)
    {L M H : ℝ} (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hmin : c * (2 : ℝ) ^ (-(j : ℝ)) ≤ M)
    (hmax : L ≤ C * (2 : ℝ) ^ (-2 * (j : ℝ)^2))
    (hi : M ≤ L ^ (η / (p + η - 1)) * H ^ ((p - 1) / (p + η - 1))) :
    c ^ ((p + η - 1) / (p - 1)) * C ^ (-(η / (p - 1))) *
      (2 : ℝ) ^ ((2 * η * (j : ℝ)^2 - (p + η - 1) * j) / (p - 1)) ≤ H :=
  have hs := sub_pos.mpr (hp.trans (lt_add_of_pos_right p hη))
  have hp₁ := sub_pos.mpr hp
  have hm := mul_pos hc (Real.rpow_pos_of_pos zero_lt_two (-(j : ℝ)))
  have he := reverse_mass_holder hp hη hL (hm.trans_le hmin) hH hi
  have h₁ := Real.rpow_le_rpow hm.le hmin (div_pos hs hp₁).le
  have h₂ := Real.rpow_le_rpow_of_nonpos he.1 hmax (neg_nonpos.mpr (div_pos hη hp₁).le)
  have hb := (mul_le_mul h₁ h₂ (Real.rpow_nonneg (hL.trans hmax) _)
    (Real.rpow_nonneg (hm.le.trans hmin) _)).trans he.2
  by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg zero_le_two _),
      Real.mul_rpow hC.le (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, mul_mul_mul_comm,
      ← Real.rpow_add (show (0 : ℝ) < 2 from zero_lt_two)] at hb
    exact le_trans (le_of_eq (congrArg
      (fun z : ℝ => c ^ ((p + η - 1) / (p - 1)) * C ^ (-(η / (p - 1))) * (2 : ℝ) ^ z)
      (by ring))) hb

/-- The term in j² has a strictly positive coefficient for every η > 0. -/
theorem mass_exponent_atTop (hp : 1 < p) (hη : 0 < η) :
    Tendsto (fun j : ℕ => (2 * η * (j : ℝ)^2 - (p + η - 1) * j) / (p - 1)) atTop atTop :=
  have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := tendsto_atTop_add_const_right _ (-(p + η - 1))
    (hj.const_mul_atTop (mul_pos zero_lt_two hη))
  have hg := (hl.atTop_mul_atTop₀ hj).atTop_mul_const (inv_pos.mpr (sub_pos.mpr hp))
  hg.congr' (Eventually.of_forall fun j => by ring)

/-- Section 3.5, step (3), with c and C fixed after choosing the time and the ball.
Only the two moment estimates from step (2) are needed for large j. -/
theorem high_local_of_moments (hp : 1 < p) (hη : 0 < η)
    (h : ℕ → Space n → ℝ) (B : Set (Space n))
    (hc : ∀ j, Continuous (h j)) (hk : ∀ j, HasCompactSupport (h j))
    (h₀ : ∀ j x, 0 ≤ h j x) {c C : ℝ} (hc₀ : 0 < c) (hC : 0 < C)
    (hmin : ∀ᶠ j : ℕ in atTop, c * (2 : ℝ) ^ (-(j : ℝ)) ≤ ∫ x in B, h j x ^ p)
    (hmax : ∀ᶠ j : ℕ in atTop, (∫ x in B, h j x) ≤ C * (2 : ℝ) ^ (-2 * (j : ℝ)^2)) :
    Tendsto (fun j => ∫ x in B, h j x ^ (p + η)) atTop atTop :=
  have hlim := (tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
    (mass_exponent_atTop hp hη)
  have hpos : 0 < c ^ ((p + η - 1) / (p - 1)) * C ^ (-(η / (p - 1))) :=
    mul_pos (Real.rpow_pos_of_pos hc₀ _) (Real.rpow_pos_of_pos hC _)
  tendsto_atTop_mono' atTop ((hmin.and hmax).mono fun j hj =>
    mass_growth_bound hp hη hc₀ hC j (integral_nonneg (h₀ j))
      (integral_nonneg fun x => Real.rpow_nonneg (h₀ j x) (p + η)) hj.1 hj.2
      (mass_holder hp hη (hc j) (hk j) (h₀ j) B)) (hlim.const_mul_atTop hpos)

end Strauss.High
end
