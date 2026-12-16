module

public import Strauss.Ten.DuhamelGreen
public import Strauss.Ten.TestOperators

/-! The distributional spatial Laplacian and the full test class in (1.3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {φ : ℝ × Space n → ℂ}
variable (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

def testCurve : ℝ → L2 n := testSlice hφ.continuous hc 2

theorem testCurve_ae (t : ℝ) :
    testCurve hφ hc t =ᵐ[volume] fun x ↦ φ (t,x) :=
  testSlice_ae hφ.continuous hc 2 t

theorem testCurve_continuous : Continuous (testCurve hφ hc) :=
  testSlice_continuous hφ.continuous hc (by simp)

theorem testCurve_compact : HasCompactSupport (testCurve hφ hc) :=
  testSlice_compact hφ.continuous hc

theorem testCurve_derivative (t : ℝ) :
    HasDerivAt (testCurve hφ hc) (testCurve (testDt_smooth hφ) (testDt_compact hc) t) t :=
  testSlice_derivative hφ.continuous hc (testDt_smooth hφ).continuous (testDt_compact hc)
    (testDt_point hφ) (by simp) t

theorem testCurve_lap (t : ℝ) :
    HasLap (testCurve hφ hc t) (testCurve (testLap_smooth hφ) (testLap_compact hc) t) := by
  have h₁ : HasCompactSupport (fun x ↦ φ (t,x)) :=
    HasCompactSupport.intro (hc.image continuous_snd) (test_zero_off (φ := φ) t)
  have h₂ : ContDiff ℝ ∞ (fun x ↦ φ (t,x)) := hφ.comp (contDiff_const.prodMk contDiff_id)
  let f := h₁.toSchwartzMap h₂
  have he : testCurve hφ hc t = f.toLp 2 volume :=
    Lp.ext ((testCurve_ae hφ hc t).trans (f.coeFn_toLp 2).symm)
  have he' : testCurve (testLap_smooth hφ) (testLap_compact hc) t = (Δ f).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [testCurve_ae (testLap_smooth hφ) (testLap_compact hc) t,
      (Δ f).coeFn_toLp 2] with x hx hy
    rw [hx,hy,SchwartzMap.laplacian_apply]
    rfl
  rw [he,he']
  exact hasLap_schwartz f

theorem testCurve_equation (J : Set ℝ) :
    IsWaveSolutionOn (testCurve hφ hc) (testCurve (testDt_smooth hφ) (testDt_compact hc))
      (testCurve (testDt_smooth (testDt_smooth hφ)) (testDt_compact (testDt_compact hc)))
      (testCurve (testBox_smooth hφ) (testBox_compact hc)) J where
  hasDerivWithinAt t _ := (testCurve_derivative hφ hc t).hasDerivWithinAt
  hasDerivWithinAt_deriv t _ :=
    (testCurve_derivative (testDt_smooth hφ) (testDt_compact hc) t).hasDerivWithinAt
  laplacian_eq t _ := by
    have he := testCurve_lap hφ hc t
    unfold HasLap at he
    rw [he]
    congr 1
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (testCurve (testDt_smooth (testDt_smooth hφ))
      (testDt_compact (testDt_compact hc)) t) (testCurve (testBox_smooth hφ) (testBox_compact hc) t),
      testCurve_ae (testDt_smooth (testDt_smooth hφ)) (testDt_compact (testDt_compact hc)) t,
      testCurve_ae (testBox_smooth hφ) (testBox_compact hc) t,
      testCurve_ae (testLap_smooth hφ) (testLap_compact hc) t] with x hx hd hb hl
    rw [hx,Pi.sub_apply,hd,hb,hl,testBox,Pi.sub_apply,sub_sub_cancel]

end Strauss.Ten
