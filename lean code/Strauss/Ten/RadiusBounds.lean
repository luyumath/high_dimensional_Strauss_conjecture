module

public import Strauss.Ten.StepCut

/-! Lemma 5.A5(3). Eliminate the splitting radius using an index where the minimum is attained. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s p μ β x R A : ℝ} {j m : ℕ} {a : ℕ → ℝ} {w : ℝ → ℝ}

def radiusTerm (s μ A : ℝ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  A^(2*μ - 2*s/j) * a j ^ (2*s/j)

theorem radiusTerm_nonneg (s μ : ℝ) (hA : 0 ≤ A) (ha : 0 ≤ a j) :
    0 ≤ radiusTerm s μ A a j :=
  mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg ha _)

theorem radius_power_eq (s μ : ℝ) (hA : 0 < A) (ha : 0 < a j)
    (hR : R = 1/16 * rootScale A a j) :
    A^(2*μ) * R^(-(2*s)) = (16:ℝ)^(2*s) * radiusTerm s μ A a j := by
  rw [hR, rootScale, radiusTerm, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/16)
    (Real.rpow_nonneg (div_pos hA ha).le _), one_div (16:ℝ),
    Real.inv_rpow (by norm_num : (0:ℝ) ≤ 16), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 16),
    inv_inv, ← Real.rpow_mul (div_pos hA ha).le,
    show 1/(j:ℝ) * -(2*s) = -(2*s/j) by ring, Real.rpow_neg (div_pos hA ha).le,
    Real.div_rpow hA.le ha.le, inv_div, Real.rpow_sub hA]
  ring

theorem radius_sum_le (s μ : ℝ) (hA : 0 < A) (ha : ∀ i, 0 ≤ a i)
    (hj : j ∈ Icc 1 m) (hj' : 0 < a j) (hR : R = 1/16 * rootScale A a j) :
    A^(2*μ) * R^(-(2*s)) ≤ (16:ℝ)^(2*s) * ∑ i ∈ Icc 1 m, radiusTerm s μ A a i := by
  rw [radius_power_eq s μ hA hj' hR]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (fun i _ ↦ radiusTerm_nonneg s μ hA.le (ha i)) hj) (by positivity)

theorem sum_orders_split {M : Type*} [AddCommMonoid M] (hm : 1 ≤ m) (f : ℕ → M) :
    ∑ j ∈ Icc 1 m, f j = f 1 + ∑ j ∈ Icc 2 m, f j := by
  have he : Icc 1 m = insert 1 (Icc 2 m) := by
    ext j
    rw [mem_Icc, mem_insert, mem_Icc]
    omega
  rw [he, sum_insert (by simp)]

def upperDerivs (s : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ Icc 2 m, |iteratedDeriv i w x|^(2*s/i)

def lineCharge (s β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  |deriv w x|^(2*s) / |w x|^β + upperDerivs s m w x

theorem upperDerivs_nonneg (s : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    0 ≤ upperDerivs s m w x :=
  sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem upperDerivs_le (s β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    upperDerivs s m w x ≤ lineCharge s β m w x :=
  le_add_of_nonneg_left (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _))

theorem lineCharge_nonneg (s β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    0 ≤ lineCharge s β m w x :=
  (upperDerivs_nonneg _ _ _ _).trans (upperDerivs_le _ _ _ _ _)

theorem radiusTerm_first (s μ : ℝ) (w : ℝ → ℝ) (x : ℝ) :
    radiusTerm s μ |w x| (jetSize w x) 1 =
      |deriv w x|^(2*s) / |w x|^(2*(s-μ)) := by
  rw [radiusTerm, jetSize_eq, Nat.factorial_one, Nat.cast_one, div_one, div_one,
    iteratedDeriv_one, show 2*μ-2*s = -(2*(s-μ)) by ring, Real.rpow_neg (abs_nonneg _),
    mul_comm, div_eq_mul_inv]

theorem radiusTerm_higher (hs : 0 < s) (hμ : s < 2*μ) (ht : |w x| ≤ 1)
    (hj : 2 ≤ j) :
    radiusTerm s μ |w x| (jetSize w x) j ≤ |iteratedDeriv j w x|^(2*s/j) := by
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0:ℝ) < j := by linarith
  have he : 0 ≤ 2*μ - 2*s/j := sub_nonneg.mpr ((div_le_iff₀ hj₀).mpr (by nlinarith))
  have hn := jetSize_nonneg w x j
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hn _)
    (Real.rpow_le_one (abs_nonneg _) ht he)).trans
      (Real.rpow_le_rpow hn (jetSize_le _ _ _) (by positivity))

theorem radius_terms_bound (hs : 0 < s) (hμ : s < 2*μ) (hm : 1 ≤ m) (ht : |w x| ≤ 1) :
    (∑ j ∈ Icc 1 m, radiusTerm s μ |w x| (jetSize w x) j) ≤
      lineCharge s (2*(s-μ)) m w x := by
  rw [sum_orders_split hm, radiusTerm_first, lineCharge]
  exact add_le_add le_rfl (sum_le_sum fun _ hj ↦ radiusTerm_higher hs hμ ht (mem_Icc.mp hj).1)

theorem radius_bounds (hs : 0 < s) (hμ : s < 2*μ) (hp : μ < p)
    (ht : |w x| ≤ 1) (hA : 0 < |w x|) (hj : j ∈ Icc 1 m) (ha : 0 < jetSize w x j)
    (hR : R = 1/16 * rootScale |w x| (jetSize w x) j) :
    |w x|^(2*p) * R^(-(2*s)) ≤ |w x|^(2*μ) * R^(-(2*s)) ∧
    |w x|^(2*μ) * R^(-(2*s)) ≤ (16:ℝ)^(2*s) * lineCharge s (2*(s-μ)) m w x := by
  have hr : 0 < R := by rw [hR]; exact mul_pos (by norm_num) (rootScale_pos hA ha)
  obtain ⟨hj₁,hjm⟩ := mem_Icc.mp hj
  exact ⟨mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hA ht (by linarith))
    (Real.rpow_nonneg hr.le _),
    (radius_sum_le s μ hA (jetSize_nonneg w x) hj ha hR).trans
      (mul_le_mul_of_nonneg_left (radius_terms_bound hs hμ (hj₁.trans hjm) ht) (by positivity))⟩

end Strauss.Ten
