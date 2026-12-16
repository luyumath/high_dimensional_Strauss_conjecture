module

public import Strauss.Ten.HolderFactors
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-! Separating the unique highest outer derivative in the regularized composition. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset
open scoped Classical ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {p δ μ x : ℝ} {k : ℕ}

def regTerm (p δ : ℝ) (w : ℝ → ℝ) (c : OrderedFinpartition k) (x : ℝ) : ℝ :=
  iteratedDeriv c.length (regPower p δ) (w x) * ∏ i, iteratedDeriv (c.partSize i) w x

theorem regTerm_sum (p : ℝ) (hδ : 0 < δ) (hw : ContDiff ℝ ∞ w) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (regPower p δ ∘ w) x =
      ∑ c : OrderedFinpartition k, regTerm p δ w c x :=
  iteratedDeriv_comp_eq_sum_orderedFinpartition
    (contDiff_regPower hδ p).contDiffAt hw.contDiffAt (by simp)

theorem regTerm_of_full (p δ : ℝ) (w : ℝ → ℝ) (c : OrderedFinpartition k)
    (he : c.length = k) (x : ℝ) :
    regTerm p δ w c x = iteratedDeriv k (regPower p δ) (w x) * (deriv w x)^k := by
  simp only [regTerm, PDE.Analysis.partSize_eq_one_of_length_eq c he, iteratedDeriv_one,
    prod_const, card_univ, Fintype.card_fin, he]

theorem regPower_expansion (p : ℝ) (hδ : 0 < δ) (hw : ContDiff ℝ ∞ w) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (regPower p δ ∘ w) x =
      iteratedDeriv k (regPower p δ) (w x) * (deriv w x)^k +
      ∑ c ∈ univ.filter (fun c : OrderedFinpartition k ↦ c.length < k), regTerm p δ w c x := by
  have he : univ.erase (OrderedFinpartition.atomic k) =
      univ.filter (fun c : OrderedFinpartition k ↦ c.length < k) := by
    ext c
    simp only [mem_erase, mem_filter, mem_univ, and_true, true_and]
    exact ⟨fun hn ↦ lt_of_le_of_ne c.length_le (hn ∘ PDE.Analysis.eq_atomic_of_length_eq c),
      fun hl h ↦ by rw [h, OrderedFinpartition.atomic_length] at hl; exact (lt_irrefl _ hl)⟩
  rw [regTerm_sum p hδ hw, ← add_sum_erase _ _ (mem_univ (OrderedFinpartition.atomic k)),
    he, regTerm_of_full p δ w _ (OrderedFinpartition.atomic_length k)]

theorem regTerm_sq_top (hδ : 0 < δ) (hd : δ < 1) (hμ : 0 < μ) (hp : μ < p)
    (hk : 1 ≤ k) (hk' : k ≤ 3) (hw : |w x| ≤ 1)
    (c : OrderedFinpartition k) (he : c.length = k) :
    regTerm p δ w c x ^ 2 ≤
      regBound p ^ 2 * (|deriv w x|^(2*(k:ℝ)) / (δ+|w x|)^(2*((k:ℝ)-μ))) := by
  have h := regPower_top_sq hδ hd hμ hp hk hk' hw
  have heq : (deriv w x ^ k)^2 = |deriv w x|^(2*(k:ℝ)) := by
    rw [← sq_abs, abs_pow, ← pow_mul, ← Real.rpow_natCast, Nat.cast_mul,
      Nat.cast_ofNat, mul_comm (k:ℝ)]
  rw [regTerm_of_full p δ w c he, mul_pow, ← sq_abs (iteratedDeriv _ _ _), heq]
  refine (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq ?_
  rw [add_comm δ]
  ring

theorem regTerm_sq_lower (hδ : 0 < δ) (hd : δ < 1) (hp : 1 < p)
    (hkp : (k:ℝ) < p+1/2) (hk : 1 ≤ k) (hk' : k ≤ 3) (hw : |w x| ≤ 1)
    (c : OrderedFinpartition k) (hl : c.length < k) :
    regTerm p δ w c x ^ 2 ≤
      regBound p ^ 2 * (∏ i, |iteratedDeriv (c.partSize i) w x|)^2 := by
  rw [regTerm, mul_pow, ← sq_abs (iteratedDeriv _ _ _), ← sq_abs (∏ _, _), abs_prod]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (regPower_strict_lower hδ hd hp hkp hk'
      (c.length_pos hk) hl hw) 2) (sq_nonneg _)

end Strauss.Ten
