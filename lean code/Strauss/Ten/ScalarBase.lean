module

public import Strauss.Ten.TaylorL2
public import Strauss.Ten.ZeroSobolev

/-! Lemma 5.A5. The two auxiliary exponents and the zeroth order estimate. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s μ : ℝ} {w : ℝ → ℝ}

theorem scalar_exponents (hs : 2 ≤ s) (hsp : s < p + 1/2) :
    ∃ μ : ℝ, s - 1/2 < μ ∧ μ < min p s ∧ 0 < 2*(s-μ) ∧ 2*(s-μ) < 1 ∧
      1 < μ ∧ s < 2*μ := by
  obtain ⟨μ,h₁,h₂⟩ := exists_between (show s - 1/2 < min p s by
    apply lt_min <;> linarith)
  have hμs := h₂.trans_le (min_le_right p s)
  exact ⟨μ, h₁, h₂, by linarith, by linarith, by linarith, by linarith⟩

def absPower (p y : ℝ) : ℝ := |y| ^ p

theorem absPower_nonneg (p y : ℝ) : 0 ≤ absPower p y :=
  Real.rpow_nonneg (abs_nonneg _) _

theorem absPower_zero (hp : 0 < p) : absPower p 0 = 0 := by
  rw [absPower, abs_zero, Real.zero_rpow hp.ne']

theorem absPower_le_self (hp : 1 ≤ p) {y : ℝ} (hy : |y| ≤ 1) :
    absPower p y ≤ |y| :=
  Real.rpow_le_self_of_le_one (abs_nonneg _) hy hp

theorem continuous_absPower (hp : 0 ≤ p) : Continuous (absPower p) :=
  continuous_id.abs.rpow_const (fun _ ↦ Or.inr hp)

theorem absPower_memLp (hp : 0 < p) (hw : Continuous w) (hc : HasCompactSupport w) :
    MemLp (fun x ↦ (absPower p (w x) : ℂ)) 2 volume := by
  apply (Complex.continuous_ofReal.comp ((continuous_absPower hp.le).comp hw)).memLp_of_hasCompactSupport
  exact (hc.comp_left (absPower_zero hp)).comp_left Complex.ofReal_zero

def linePower (hp : 0 < p) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) : FourierL2 ℝ :=
  (absPower_memLp hp hw.continuous hc).toLp _

theorem linePower_ae (hp : 0 < p) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    ⇑(linePower hp hw hc) =ᵐ[volume] fun x ↦ (absPower p (w x) : ℂ) :=
  (absPower_memLp hp hw.continuous hc).coeFn_toLp

theorem linePower_norm_le (hp : 1 < p) (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (ht : eLpNorm w ⊤ volume ≤ 1) :
    ‖linePower (zero_lt_one.trans hp) hw hc‖ ≤ ‖(lineData hw hc).toLp 2‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [linePower_ae (zero_lt_one.trans hp) hw hc,
    (lineData hw hc).coeFn_toLp 2] with x hx hy
  rw [hx, hy, lineData_apply, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (absPower_nonneg _ _)]
  exact absPower_le_self hp.le (abs_le_of_top_le hw hc ht x)

end Strauss.Ten
