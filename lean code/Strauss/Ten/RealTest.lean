module

public import Strauss.Ten.TestEquation

/-! Complexification of real test functions commutes with the time and wave operators. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {ψ : ℝ × Space n → ℝ}
variable (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)

def complexTest (ψ : ℝ × Space n → ℝ) (z : ℝ × Space n) : ℂ := ψ z

include hψ in
theorem complexTest_smooth : ContDiff ℝ ∞ (complexTest ψ) :=
  Complex.ofRealCLM.contDiff.comp hψ

include hc in
theorem complexTest_compact : HasCompactSupport (complexTest ψ) :=
  hc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero

include hψ in
theorem complexTest_dt : testDt (complexTest ψ) = complexTest (testDt ψ) := by
  ext1 z
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z.1
    (testDt_point hψ z.1 z.2)).deriv

include hψ in
theorem complexTest_lap : testLap (complexTest ψ) = complexTest (testLap ψ) := by
  ext1 z
  have hs : ContDiff ℝ 2 (fun x ↦ ψ (z.1,x)) :=
    (hψ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  exact hs.contDiffAt.laplacian_CLM_comp_left (l := Complex.ofRealCLM)

include hψ in
theorem complexTest_box : testBox (complexTest ψ) = complexTest (testBox ψ) := by
  rw [testBox,complexTest_dt hψ,complexTest_dt (testDt_smooth hψ),complexTest_lap hψ]
  ext1 z
  rw [Pi.sub_apply,complexTest,complexTest,complexTest,testBox,Pi.sub_apply,Complex.ofReal_sub]

theorem complexTest_dt_ae (t : ℝ) :
    ⇑(testCurve (testDt_smooth (complexTest_smooth hψ))
      (testDt_compact (complexTest_compact hc)) t) =ᵐ[volume]
        fun x ↦ Complex.ofReal (testDt ψ (t,x)) := by
  refine (testCurve_ae _ _ t).trans ?_
  rw [complexTest_dt hψ]
  exact .rfl

theorem complexTest_box_ae (t : ℝ) :
    ⇑(testCurve (testBox_smooth (complexTest_smooth hψ))
      (testBox_compact (complexTest_compact hc)) t) =ᵐ[volume]
        fun x ↦ Complex.ofReal (testBox ψ (t,x)) := by
  refine (testCurve_ae _ _ t).trans ?_
  rw [complexTest_box hψ]
  exact .rfl

end Strauss.Ten
