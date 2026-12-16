module

public import Strauss.Ten.JetDeriv
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Lemma 5.A5(1). Derivatives on both open half-lines and their sizes on the Taylor range. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset Topology Filter Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p y A x z R : ℝ} {i m : ℕ} {w : ℝ → ℝ}

theorem contDiffAt_absPower (p : ℝ) (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (absPower p) y :=
  (contDiffAt_abs hy).rpow_const_of_ne (abs_ne_zero.mpr hy)

theorem absPower_iterated_pos (p : ℝ) (i : ℕ) (hy : 0 < y) :
    iteratedDeriv i (absPower p) y = (descPochhammer ℝ i).eval p * y ^ (p - i) := by
  have he : absPower p =ᶠ[𝓝 y] (fun t : ℝ ↦ t ^ p) := by
    filter_upwards [Ioi_mem_nhds hy] with t ht
    rw [absPower, abs_of_pos ht]
  rw [he.iteratedDeriv_eq i, iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const]

theorem absPower_iterated_abs (p : ℝ) (i : ℕ) (hy : y ≠ 0) :
    |iteratedDeriv i (absPower p) y| = |(descPochhammer ℝ i).eval p| * |y| ^ (p - i) := by
  have h : |iteratedDeriv i (absPower p) y| = |iteratedDeriv i (absPower p) (|y|)| := by
    rcases hy.lt_or_gt with h | h
    · have he : (fun t ↦ absPower p (-t)) = absPower p := by
        funext t
        rw [absPower, absPower, abs_neg]
      have hi := iteratedDeriv_comp_neg i (absPower p) y
      rw [he] at hi
      rw [abs_of_neg h, hi, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    · rw [abs_of_pos h]
  rw [h, absPower_iterated_pos p i (abs_pos.mpr hy), abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) (p - i))]

def powerFactor (p : ℝ) (i : ℕ) : ℝ :=
  |(descPochhammer ℝ i).eval p| * ((4/3 : ℝ)^p / (2/3 : ℝ)^i)

def powerConst (p : ℝ) : ℝ := 1 + ∑ i ∈ range 5, powerFactor p i

theorem powerFactor_nonneg (p : ℝ) (i : ℕ) : 0 ≤ powerFactor p i := by
  unfold powerFactor
  positivity

theorem powerConst_pos (p : ℝ) : 0 < powerConst p :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ ↦ powerFactor_nonneg p i)

theorem powerFactor_le (p : ℝ) (hi : i ≤ 4) : powerFactor p i ≤ powerConst p := by
  exact (single_le_sum (f := powerFactor p) (fun j _ ↦ powerFactor_nonneg _ _)
    (mem_range.mpr (show i < 5 by omega))).trans (le_add_of_nonneg_left zero_le_one)

theorem power_scale_bound (hp : 0 ≤ p) (i : ℕ) (hA : 0 < A)
    (hy : 2/3 * A ≤ |y|) (hy' : |y| ≤ 4/3 * A) :
    |y| ^ (p - i) ≤ ((4/3:ℝ)^p / (2/3:ℝ)^i) * A ^ (p - i) := by
  have hy₀ : 0 < |y| := (by positivity : 0 < (2/3:ℝ)*A).trans_le hy
  rw [Real.rpow_sub_natCast hy₀.ne', Real.rpow_sub_natCast hA.ne',
    div_mul_div_comm, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4/3) hA.le, ← mul_pow]
  exact div_le_div₀ (by positivity) (Real.rpow_le_rpow hy₀.le hy' hp)
    (pow_pos (by positivity) i) (pow_le_pow_left₀ (by positivity) hy i)

theorem absPower_derivative (hp : 0 ≤ p) (hi : i ≤ 4) (hA : 0 < |w x|)
    (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) :
    |iteratedDeriv i (absPower p) (taylorAt m w x z)| ≤ powerConst p * |w x| ^ (p - i) := by
  obtain ⟨h₁,h₂⟩ := taylorAt_range hb hz
  rw [absPower_iterated_abs _ _ (taylorAt_ne_zero hA hb hz)]
  refine (mul_le_mul_of_nonneg_left (power_scale_bound hp i hA h₁ h₂) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (powerFactor_le p hi) (Real.rpow_nonneg hA.le _)

end Strauss.Ten
