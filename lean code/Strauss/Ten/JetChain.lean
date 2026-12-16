module

public import Strauss.Ten.AbsDeriv
public import Strauss.Ten.Vendor.PDE.Analysis.Calculus.FaaDiBrunoBounds

/-! Lemma 5.A5(1). Ordered partitions preserve both the power of the amplitude and the total order. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p A R x z : ℝ} {m : ℕ} {w : ℝ → ℝ}

theorem iterated_comp_abs_le {g f : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g (f z))
    (hf : ContDiffAt ℝ ∞ f z) (k : ℕ) :
    |iteratedDeriv k (g ∘ f) z| ≤
      ∑ c : OrderedFinpartition k,
        |iteratedDeriv c.length g (f z)| *
          ∏ i, |iteratedDeriv (c.partSize i) f z| := by
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedFDeriv_comp hg hf (by simp : (k : ℕ∞ω) ≤ ∞), FormalMultilinearSeries.taylorComp]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition ftaylorSeries
  refine (c.norm_compAlongOrderedFinpartition_le _ _).trans_eq ?_
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]

theorem jet_prod_le (hm : m ≤ 3) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R)
    (c : OrderedFinpartition 4) :
    (∏ i, |iteratedDeriv (c.partSize i) (taylorAt m w x) z|) ≤
    (24 * |w x|)^c.length / R^4 := by
  refine (prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦
    taylorAt_derivative hm hR hb hz (c.partSize_pos i))).trans_eq ?_
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum,
    PDE.Analysis.sum_partSize]

theorem power_jet_cancel (p : ℝ) (hA : 0 < A) (hR : 0 < R) {j : ℕ} (hj : j ≤ 4) :
    powerConst p * A^(p - j) * ((24*A)^j / R^4) ≤
      (powerConst p * 24^4) * A^p / R^4 := by
  have h : (24 : ℝ)^j ≤ 24^4 := pow_le_pow_right₀ (by norm_num) hj
  have hC := powerConst_pos p
  calc
    _ = (powerConst p * 24^j) * A^p / R^4 := by
      rw [Real.rpow_sub_natCast hA.ne', mul_pow]
      field_simp
    _ ≤ _ := by gcongr

def jetFourthConst (p : ℝ) : ℝ :=
  (1 + Fintype.card (OrderedFinpartition 4) : ℝ) * (powerConst p * 24^4)

theorem jetFourthConst_pos (p : ℝ) : 0 < jetFourthConst p := by
  have := powerConst_pos p
  unfold jetFourthConst
  positivity

theorem power_jet_fourth (hp : 0 ≤ p) (hm : m ≤ 3) (hA : 0 < |w x|) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R) (hz : |z| ≤ 4*R) :
    |iteratedDeriv 4 (absPower p ∘ taylorAt m w x) z| ≤
      jetFourthConst p * |w x|^p / R^4 := by
  have hC := powerConst_pos p
  have hg := contDiffAt_absPower p (taylorAt_ne_zero hA hb hz)
  have hf := (contDiff_taylorAt m w x).contDiffAt (x := z)
  refine (iterated_comp_abs_le hg hf 4).trans ?_
  refine (sum_le_card_nsmul _ _ ((powerConst p * 24^4) * |w x|^p / R^4) ?_).trans ?_
  · intro c _
    exact (mul_le_mul (absPower_derivative hp c.length_le hA hb hz) (jet_prod_le hm hR hb hz c)
      (prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)).trans
        (power_jet_cancel p hA hR c.length_le)
  · rw [nsmul_eq_mul, card_univ, jetFourthConst]
    have hn : 0 ≤ (powerConst p * 24^4) * |w x|^p / R^4 := by positivity
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hn).trans_eq
      (by ring)

end Strauss.Ten
