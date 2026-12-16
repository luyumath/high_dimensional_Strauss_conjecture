module

public import Strauss.Ten.JetChain

/-! Lemma 5.A5(1). Iterate the fundamental theorem of calculus only on the segment of the differences. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {f : ℝ → ℝ} {x h C R p : ℝ} {m : ℕ} {w : ℝ → ℝ}

theorem contDiffAt_iterated (hf : ContDiffAt ℝ ∞ f x) (k : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv k f) x := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) ℝ).symm.toContinuousLinearEquiv.contDiff
    |>.contDiffAt.comp x (hf.iteratedFDeriv_right (by simp))

theorem contDiffAt_forward (hf : ContDiffAt ℝ ∞ f x) (hf' : ContDiffAt ℝ ∞ f (x+h)) :
    ContDiffAt ℝ ∞ (fwdDiff h f) x :=
  (hf'.comp x (contDiffAt_id.add contDiffAt_const)).sub hf

theorem forward_iterated_integral (k : ℕ) (hh : 0 ≤ h)
    (hf : ∀ y ∈ Icc x (x+h), ContDiffAt ℝ ∞ f y) :
    iteratedDeriv k (fwdDiff h f) x = ∫ y in x..x+h, iteratedDeriv (k+1) f y := by
  have hle : x ≤ x+h := le_add_of_nonneg_right hh
  have hc : ContinuousOn (iteratedDeriv (k+1) f) (Icc x (x+h)) :=
    fun y hy ↦ (contDiffAt_iterated (hf y hy) _).continuousAt.continuousWithinAt
  have hd : ∀ y ∈ uIcc x (x+h), HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f y) y := by
    rw [uIcc_of_le hle, iteratedDeriv_succ]
    intro y hy
    exact ((contDiffAt_iterated (hf y hy) k).differentiableAt (by simp)).hasDerivAt
  have hshift : ContDiffAt ℝ k (fun y ↦ f (y + h)) x :=
    ((hf (x+h) ⟨hle,le_rfl⟩).comp x (contDiffAt_id.add contDiffAt_const)).of_le (by simp)
  change iteratedDeriv k ((fun y ↦ f (y + h)) - f) x = _
  rw [iteratedDeriv_sub hshift ((hf x ⟨le_rfl,hle⟩).of_le (by simp)),
    iteratedDeriv_comp_add_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hle)]

theorem forward_iterated_bound (k : ℕ) (hh : 0 ≤ h)
    (hf : ∀ y ∈ Icc x (x+h), ContDiffAt ℝ ∞ f y)
    (hb : ∀ y ∈ Icc x (x+h), |iteratedDeriv (k+1) f y| ≤ C) :
    |iteratedDeriv k (fwdDiff h f) x| ≤ C*h := by
  rw [forward_iterated_integral k hh hf, ← Real.norm_eq_abs]
  have hle : x ≤ x+h := le_add_of_nonneg_right hh
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) ?_).trans_eq ?_
  · intro y hy
    rw [Real.norm_eq_abs]
    exact hb y (by rw [← uIcc_of_le hle]; exact uIoc_subset_uIcc hy)
  · rw [add_sub_cancel_left, abs_of_nonneg hh]

theorem forward_ftc (k : ℕ) (hh : 0 ≤ h)
    (hf : ∀ y ∈ Icc 0 (k*h), ContDiffAt ℝ ∞ f y)
    (hb : ∀ y ∈ Icc 0 (k*h), |iteratedDeriv k f y| ≤ C) :
    |(fwdDiff h)^[k] f 0| ≤ C * h^k := by
  induction k generalizing f C with
  | zero =>
    simpa using hb 0 (by simp)
  | succ k ih =>
    have sub : ∀ y ∈ Icc 0 (k*h), Icc y (y+h) ⊆ Icc 0 ((k+1:ℕ)*h) := by
      intro y hy z hz
      refine ⟨hy.1.trans hz.1, hz.2.trans ?_⟩
      push_cast
      linarith [hy.2]
    rw [Function.iterate_succ_apply]
    refine (ih (f := fwdDiff h f) (C := C*h) ?_ ?_).trans_eq (by ring)
    · intro y hy
      have hl : y ≤ y+h := le_add_of_nonneg_right hh
      exact contDiffAt_forward (hf y (sub y hy ⟨le_rfl,hl⟩))
        (hf (y+h) (sub y hy ⟨hl,le_rfl⟩))
    · intro y hy
      exact forward_iterated_bound k hh (fun z hz ↦ hf z (sub y hy hz))
        (fun z hz ↦ hb z (sub y hy hz))

theorem power_jet_difference (hp : 0 ≤ p) (hm : m ≤ 3) (hA : 0 < |w x|)
    (hh : 0 < h) (hhR : h ≤ R) (hb : jetBound m |w x| (jetSize w x) R) :
    |(fwdDiff h)^[4] (absPower p ∘ taylorAt m w x) 0| ≤
       jetFourthConst p * |w x|^p * (h/R)^4 := by
  have hz : ∀ z ∈ Icc 0 ((4:ℕ)*h), |z| ≤ 4*R := by
    intro z h
    rw [abs_of_nonneg h.1]
    exact h.2.trans (by norm_num; linarith)
  refine (forward_ftc 4 hh.le (f := absPower p ∘ taylorAt m w x) ?_
    (fun z h' ↦ power_jet_fourth hp hm hA (hh.trans_le hhR) hb (hz z h'))).trans_eq ?_
  · exact fun z h' ↦ (contDiffAt_absPower p (taylorAt_ne_zero hA hb (hz z h'))).comp z
      (contDiff_taylorAt m w x).contDiffAt
  · rw [div_pow]; ring

end Strauss.Ten
