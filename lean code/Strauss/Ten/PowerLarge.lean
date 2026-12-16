module

public import Strauss.Ten.JetCaps

/-! Lemma 5.A5(2). The large-step pointwise inequality, valid for every positive step. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Finset

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {μ p h x : ℝ} {w : ℝ → ℝ} {m j l : ℕ}

theorem capPower_max (μ a b : ℝ) :
    capPower μ (max a b) ≤ max (capPower μ a) (capPower μ b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_max_right _ _
  · rw [max_eq_left h]
    exact le_max_left _ _

theorem capPower_max_le (hμ : 1 ≤ μ) (hh : 0 ≤ h) (hj : j ∈ Icc 1 m)
    (w : ℝ → ℝ) (x : ℝ) :
    capPower μ (max |w x| (max (jetSize w x j * h^j) (taylorErrorSum m w x h))) ≤
      |w x|^μ + jetCaps m μ w x h + taylorErrorSum m w x h := by
  have hn := jetCaps_nonneg m μ w x hh
  have he := taylorErrorSum_nonneg m w x h
  have hw := Real.rpow_nonneg (abs_nonneg (w x)) μ
  refine (capPower_max μ _ _).trans (max_le ?_ ((capPower_max μ _ _).trans (max_le ?_ ?_)))
  · exact (min_le_right _ _).trans (by linarith)
  · exact (jetCap_le μ w x hh hj).trans (by linarith)
  · exact (capPower_le hμ he).trans (by linarith)

theorem power_step_large (hμ : 1 ≤ μ) (hp : μ ≤ p) (hm₁ : 1 ≤ m) (hm : m ≤ 3)
    (ht : ∀ y, |w y| ≤ 1) (hh : 0 ≤ h) (hl : l ≤ 4) (x : ℝ) :
    |(absPower p ∘ w) (x+l*h)| ≤
    (194:ℝ)^μ * (|w x|^μ + jetCaps m μ w x h + taylorErrorSum m w x h) := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (Icc 1 m) (fun i ↦ jetSize w x i * h^i)
    (nonempty_Icc.mpr hm₁)
  let B := max |w x| (max (jetSize w x j * h^j) (taylorErrorSum m w x h))
  have h₀ : |w x| ≤ B := le_max_left _ _
  have h₁ : jetSize w x j * h^j ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : taylorErrorSum m w x h ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hb := jet_max_bound hm hh hl h₀ (fun i hi ↦ (hmax i hi).trans h₁) h₂
  rw [Function.comp_apply, abs_of_nonneg (absPower_nonneg _ _)]
  exact (capPower_bound (zero_le_one.trans hμ) hp (abs_nonneg _) (ht _)
    ((abs_nonneg _).trans h₀) hb).trans
    (mul_le_mul_of_nonneg_left (capPower_max_le hμ hh hj w x) (by positivity))

def largeConst (μ : ℝ) : ℝ := 16 * (194:ℝ)^μ

theorem largeConst_pos (μ : ℝ) : 0 < largeConst μ := by
  unfold largeConst
  positivity

theorem power_fourth_large (hμ : 1 ≤ μ) (hp : μ ≤ p) (hm₁ : 1 ≤ m) (hm : m ≤ 3)
    (ht : ∀ y, |w y| ≤ 1) (hh : 0 ≤ h) (x : ℝ) :
    |(fwdDiff h)^[4] (absPower p ∘ w) x| ≤
    largeConst μ * (|w x|^μ + jetCaps m μ w x h + taylorErrorSum m w x h) := by
  rw [largeConst, mul_assoc]
  have hc := jetCaps_nonneg m μ w x hh
  have he := taylorErrorSum_nonneg m w x h
  exact real_fourth_bound (by positivity) (fun _ hl ↦ power_step_large hμ hp hm₁ hm ht hh hl x)

end Strauss.Ten
