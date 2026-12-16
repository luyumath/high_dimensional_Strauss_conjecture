module

public import Strauss.Ten.StepAE

/-! Lemma 5.A5(3). Integrating the two terms of Lemma 5.A3 and the five errors from Lemma 5.A4. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s β : ℝ} {m : ℕ} {w : ℝ → ℝ}

theorem lineCharge_integral (hs : 2 ≤ s) (hs' : s < 4) (hβ : 0 < β) (hb : β < 1)
    (hm : (m:ℝ) ≤ s) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → Integrable (lineCharge s β m w) ∧
      (∫ x, lineCharge s β m w x) ≤ K * lineNormSq s hw hc := by
  obtain ⟨C,D,hC,hD,_,h⟩ := zeroWeight_sobolev hs hs' hβ hb
  let S := Finset.Icc 2 m
  refine ⟨D + S.card*C, by positivity, fun {w} hw hc ht ↦ ?_⟩
  obtain ⟨hder,_,hi,hwgt⟩ := h hw hc ht
  let f (x : ℝ) := |deriv w x|^(2*s) / |w x|^β
  let g (j : ℕ) (x : ℝ) := |iteratedDeriv j w x|^(2*s/j)
  have hS : MeasurableSet {x | w x ≠ 0} :=
    (isOpen_ne_fun hw.continuous continuous_const).measurableSet
  have he : {x | w x ≠ 0}.indicator f = f := by
    funext x
    by_cases hx : w x ≠ 0
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      simp [f, not_ne_iff.mp hx, Real.zero_rpow hβ.ne']
  have hf : Integrable f := he ▸ hi.integrable_indicator hS
  have hf' : (∫ x, f x) ≤ D * lineNormSq s hw hc := by
    rw [← he, integral_indicator hS]
    exact hwgt
  have hj : ∀ j ∈ S, Integrable (g j) ∧ (∫ x, g j x) ≤ C * lineNormSq s hw hc := by
    intro j hj
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hj
    exact hder j (by omega) (le_trans (Nat.cast_le.mpr hu) hm)
  have hg : Integrable (upperDerivs s m w) :=
    integrable_finsetSum S (fun j h ↦ (hj j h).1)
  have hg' : (∫ x, upperDerivs s m w x) ≤ S.card*C*lineNormSq s hw hc := by
    change (∫ x, ∑ j ∈ S, g j x) ≤ _
    rw [integral_finsetSum S (fun j h ↦ (hj j h).1)]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j h ↦ (hj j h).2)).trans_eq ?_
    rw [nsmul_eq_mul, mul_assoc]
  refine ⟨hf.add hg, ?_⟩
  change (∫ x, f x + upperDerivs s m w x) ≤ _
  rw [integral_add hf hg, add_mul]
  exact add_le_add hf' hg'

theorem measurable_errorMass (s : ℝ) (m : ℕ) (hw : ContDiff ℝ ∞ w) (l : ℕ) :
    Measurable (fun x ↦ errorMass s m w x l) :=
  (measurable_taylorIntegrand s m hw l).ennreal_ofReal.lintegral_prod_right'
    (ν := volume.restrict (Ioi 0))

theorem sum_errorMass (hm : (m:ℝ) < s) (hs : s < (m:ℝ)+1)
    (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    (∫⁻ x, ∑ l ∈ Finset.range 5, errorMass s m w x l) ≤
    ENNReal.ofReal (5 * taylorControl s m * lineNormSq s hw hc) := by
  rw [lintegral_finsetSum _ (fun l _ ↦ measurable_errorMass s m hw l)]
  have hl : ∀ l ∈ Finset.range 5, (∫⁻ x, errorMass s m w x l) ≤
      ENNReal.ofReal (taylorControl s m * lineNormSq s hw hc) := by
    intro l hl
    have hl₄ : l ≤ 4 := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
    exact taylor_total_le hm hs hw hc (Nat.cast_nonneg l) (by exact_mod_cast hl₄)
  refine (Finset.sum_le_card_nsmul _ _ _ hl).trans_eq ?_
  rw [Finset.card_range, nsmul_eq_mul, mul_assoc (5:ℝ),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_ofNat, Nat.cast_ofNat]

theorem pointCharge_integral (hs : 2 ≤ s) (hs' : s < 4) (hβ : 0 < β) (hb : β < 1)
    (hm : (m:ℝ) < s) (hm' : s < (m:ℝ)+1) :
    ∃ K : ℝ, 0 < K ∧ ∀ {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w),
      eLpNorm w ⊤ volume ≤ 1 → (∫⁻ x, pointCharge s β m w x) ≤
        ENNReal.ofReal (K * lineNormSq s hw hc) := by
  obtain ⟨C,hC,h⟩ := lineCharge_integral hs hs' hβ hb hm.le
  have hT := taylorControl_pos s m
  refine ⟨C + 5*taylorControl s m, by positivity, fun {w} hw hc ht ↦ ?_⟩
  obtain ⟨hi,hbnd⟩ := h hw hc ht
  have hn := lineNormSq_nonneg s hw hc
  have hmeas := Finset.measurable_sum (Finset.range 5) (fun l _ ↦ measurable_errorMass s m hw l)
  unfold pointCharge
  rw [lintegral_add_right _ hmeas,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (lineCharge_nonneg s β m w)),
    add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (ENNReal.ofReal_le_ofReal hbnd) (sum_errorMass hm hm' hw hc)

end Strauss.Ten
