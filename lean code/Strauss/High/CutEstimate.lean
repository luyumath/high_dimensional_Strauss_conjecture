module

public import Strauss.High.CutAnnulus
import Mathlib.Tactic.Linarith

/-! Reducing the pointwise inequality to the absolute error on the annulus. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p κ R L B b l M : ℝ}

theorem cut_lower (hp : 1 < p) (d : ℝ) (θ : Space n → ℝ) (f : ℝ → Space n → ℝ)
    (t : ℝ) (x : Space n) (h₁ : 0 ≤ θ x) (h₂ : θ x ≤ 1) (hf : 0 ≤ f t x)
    (hw : patchCoeff p * (f t x^p + d * f t x) ≤ TauCeti.waveOp f t x) :
    patchCoeff p * ((θ x * f t x)^p + d * (θ x * f t x)) - cutError θ (f t) x ≤
      θ x * TauCeti.waveOp f t x - cutError θ (f t) x := by
  have h₃ := mul_nonneg h₁ (sub_nonneg.mpr hw)
  have h₄ := mul_nonneg (mul_nonneg (patchCoeff_pos hp).le
    (sub_nonneg.mpr (Real.rpow_le_self_of_le_one h₁ h₂ hp.le))) (Real.rpow_nonneg hf p)
  have hid := cut_residual_identity (K := patchCoeff p) (p := p) (d := d) t x h₁ hf
  linarith only [hid, h₃, h₄]

theorem patchTest_wave (hp : 1 < p) (hκ : 0 < κ) (hκ' : κ < 1/4)
    (hR : 0 < R) (hL : 0 < L) (hB : 0 < B) (hb : 0 < b) (hl : 0 < l)
    (a : ℝ) (i : Index n) (t : ℝ) (x : Space n)
    (hw : ∀ y : Space n, ‖y‖ ≤ 2*κ*R →
      let f := innerCorrection (n := n) a B b R L l (i.1*L)
      patchCoeff p * (f t y^p + M^(p-1) * f t y) ≤ TauCeti.waveOp f t y) :
    let u := patchTest hκ hκ' hR hL a B b l i
    let f := innerCorrection (n := n) a B b R L l (i.1*L)
    let y := x - cubeCenter R i.2
    patchCoeff p * (u (t,x)^p + M^(p-1) * u (t,x)) - cutError (spaceCut hκ R) (f t) y ≤
      Weak.wave u (t,x) := by
  let f := innerCorrection (n := n) a B b R L l (i.1*L)
  let y := x - cubeCenter R i.2
  dsimp only
  rw [wave_patchTest]
  change patchCoeff p * ((spaceCut hκ R y * f t y)^p + M^(p-1) * (spaceCut hκ R y * f t y)) -
    cutError (spaceCut hκ R) (f t) y ≤
    spaceCut hκ R y * TauCeti.waveOp f t y - cutError (spaceCut hκ R) (f t) y
  rcases le_total ‖y‖ (2*κ*R) with hi | ho
  · exact cut_lower hp _ _ _ _ _ (spaceCut_bounds hκ R y).1 (spaceCut_bounds hκ R y).2
      (innerCorrection_nonneg hl hB hb _ _ _ _ _ _) (hw y hi)
  · rw [(cutError_outer hκ hR (f t) ho).1]
    simp [Real.zero_rpow (zero_lt_one.trans hp).ne']

theorem cutError_control (hκ : 0 < κ) (hR : 0 < R) (g : Space n → ℝ) (x : Space n)
    {d : ℝ} (hd : 0 ≤ d)
    (herr : κ*R < ‖x‖ → ‖x‖ < 2*κ*R → |cutError (spaceCut hκ R) g x| ≤ d) :
    cutError (spaceCut hκ R) g x ≤ d := by
  rcases le_or_gt ‖x‖ (κ*R) with hi | hi
  · rw [cutError_inner hκ hR g hi]
    exact hd
  rcases le_or_gt (2*κ*R) ‖x‖ with ho | ho
  · rw [(cutError_outer hκ hR g ho).2]
    exact hd
  exact (le_abs_self _).trans (herr hi ho)

end Strauss.High.Grid
end
