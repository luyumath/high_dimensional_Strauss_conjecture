module

public import Strauss.Ten.CapCharge

/-! Lemma 5.A5(3). The two step integrals at a fixed point, and the case of a constant Taylor polynomial. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s μ β R x p : ℝ} {w : ℝ → ℝ} {m : ℕ}

def fourthStep (p : ℝ) (w : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (fwdDiff h)^[4] (absPower p ∘ w) x

def earlyConst (s p : ℝ) : ℝ :=
  2 * (jetFourthConst p ^ 2 * ((16:ℝ)^(2*s)/(8-2*s)) + errorConst p ^ 2 * 5)

def lateConst (s μ : ℝ) : ℝ :=
  largeConst μ ^ 2 * (2 * (2 * ((16:ℝ)^(2*s)/(2*s) + capsConst s μ) + 5))

theorem earlyConst_pos (hs : s < 4) (p : ℝ) : 0 < earlyConst s p := by
  have hd : 0 < 8-2*s := by linarith
  have hc := jetFourthConst_pos p
  unfold earlyConst
  positivity

theorem lateConst_pos (hs : 0 < s) (hμ : s < 2*μ) (hμs : μ < s) :
    0 < lateConst s μ := by
  have h₁ := capsConst_pos hs hμ hμs
  have h₂ := largeConst_pos μ
  unfold lateConst
  positivity

theorem stepMass_early (hs : s < 4) (hp : 1 < p) (hm : m ≤ 3)
    (hw : ContDiff ℝ ∞ w) (ht : ∀ y, |w y| ≤ 1) (hA : 0 < |w x|) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R)
    (hv : |w x|^(2*p) * R^(-(2*s)) ≤ (16:ℝ)^(2*s) * lineCharge s β m w x) :
    stepMass s (Ioo 0 R) (fourthStep p w x) ≤
      ENNReal.ofReal (earlyConst s p) * pointCharge s β m w x := by
  have hd : 0 < 8-2*s := by linarith
  have hu := (stepMass_fourth hR hs hA.le p).le.trans (charge_div_bound (by positivity) hd hv)
  have hu' := stepMass_scale_bound (jetFourthConst p) hu
  have he := stepMass_scale_bound (errorConst p) (stepMass_errors s β m hw x
    (Ioo_subset_Ioi_self : Ioo 0 R ⊆ Ioi (0:ℝ)))
  have hm' : Measurable (fun h : ℝ ↦ jetFourthConst p * (|w x|^p * (h/R)^4)) :=
    (continuous_const.mul (continuous_const.mul ((continuous_id.div_const R).pow 4))).measurable
  refine le_trans ?_ (stepMass_add_bound measurableSet_Ioo Ioo_subset_Ioi_self
    (by positivity) (by positivity) hm' hu' he)
  refine stepMass_mono s measurableSet_Ioo Ioo_subset_Ioi_self fun h hh ↦ ?_
  rw [← mul_assoc]
  exact power_fourth_small hp hm ht hA hh.1 hh.2.le hb

theorem stepMass_late (hs : 0 < s) (hμ : s < 2*μ) (hμ₁ : 1 < μ)
    (hμs : μ < s) (hp : μ < p) (hm₁ : 1 ≤ m) (hm : m ≤ 3)
    (hw : ContDiff ℝ ∞ w) (ht : ∀ y, |w y| ≤ 1) (hR : 0 < R)
    (hb : jetBound m |w x| (jetSize w x) R)
    (hv : |w x|^(2*μ) * R^(-(2*s)) ≤ (16:ℝ)^(2*s) * lineCharge s β m w x) :
    stepMass s (Ioi R) (fourthStep p w x) ≤
      ENNReal.ofReal (lateConst s μ) * pointCharge s β m w x := by
  have hd := Ioi_subset_Ioi hR.le
  have hc := capsConst_pos hs hμ hμs
  have ha := (stepMass_constant hR hs (abs_nonneg (w x)) μ).le.trans
    (charge_div_bound (by positivity) (by positivity) hv)
  have hj := stepMass_jetCaps hs hμ hμs hm₁ hm hR hb hv
  have ht₁ := stepMass_add_bound measurableSet_Ioi hd (by positivity) hc.le measurable_const ha hj
  have ht₂ := stepMass_add_bound measurableSet_Ioi hd (by positivity) (by norm_num)
    (measurable_const.add (measurable_jetCaps m μ w x)) ht₁ (stepMass_errors s β m hw x hd)
  refine le_trans ?_ (stepMass_scale_bound (largeConst μ) ht₂)
  exact stepMass_mono s measurableSet_Ioi hd
    (fun _ hh ↦ power_fourth_large hμ₁.le hp.le hm₁ hm ht (hR.trans hh).le x)

theorem stepMass_flat (s β : ℝ) (hp : 1 < p) (hw : ContDiff ℝ ∞ w)
    (ht : ∀ y, |w y| ≤ 1) (hf : ∀ i ∈ Finset.Icc 1 m, jetSize w x i = 0) :
    stepMass s (Ioi 0) (fourthStep p w x) ≤
      ENNReal.ofReal (errorConst p^2 * 5) * pointCharge s β m w x := by
  refine le_trans ?_ (stepMass_scale_bound (errorConst p)
    (stepMass_errors s β m hw x (Subset.refl _)))
  exact stepMass_mono s measurableSet_Ioi (Subset.refl _) (fun h _ ↦ power_fourth_flat hp ht hf h)

end Strauss.Ten
