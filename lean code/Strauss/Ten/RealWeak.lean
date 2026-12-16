module

public import Strauss.Ten.RealTest
public import Strauss.Ten.TestInner

/-! The iterated real integral identity in (1.3), retaining the initial scale. -/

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

variable {h k a b : L2 n} {F : ℝ → L2 n} {σ ε : ℝ}
variable {u G : ℝ → Space n → ℝ} {f g : Space n → ℝ}

theorem complexTest_ae (t : ℝ) :
    ⇑(testCurve (complexTest_smooth hψ) (complexTest_compact hc) t) =ᵐ[volume]
      fun x ↦ (ψ (t,x) : ℂ) :=
  testCurve_ae _ _ t

theorem testPairing_real {U : ℝ → L2 n} {t : ℝ}
    (hu : ∀ᵐ x ∂volume, (U t x).re = u t x)
    (hG : ∀ᵐ x ∂volume, (F t x).re = G t x) :
    Integrable (fun x ↦ u t x * testBox ψ (t,x) - G t x * ψ (t,x)) volume ∧
    (testPairing (complexTest_smooth hψ) (complexTest_compact hc) U F t).re =
      ∫ x, u t x * testBox ψ (t,x) - G t x * ψ (t,x) :=
  test_inner_diff (complexTest_box_ae hψ hc t) (complexTest_ae hψ hc t) hu hG

theorem test_initial_real
    (hf : ∀ᵐ x ∂volume, (h x).re = ε * f x) (hg : ∀ᵐ x ∂volume, (k x).re = ε * g x) :
    (inner ℂ (testCurve (complexTest_smooth hψ) (complexTest_compact hc) 0) k -
      inner ℂ (testCurve (testDt_smooth (complexTest_smooth hψ))
        (testDt_compact (complexTest_compact hc)) 0) h).re =
      ε * ∫ x, g x * ψ (0,x) - f x * testDt ψ (0,x) := by
  rw [(test_inner_diff (complexTest_ae hψ hc 0) (complexTest_dt_ae hψ hc 0) hg hf).2,
    ← integral_const_mul]
  simp only [mul_sub,mul_assoc]

include hψ hc in
theorem real_weak_integral (hσ : 0 ≤ σ) (hh : HasLap h a) (hk : HasLap k b)
    (hf : ∀ᵐ x ∂volume, (h x).re = ε * f x) (hg : ∀ᵐ x ∂volume, (k x).re = ε * g x)
    (hF : IntegrableHs σ F forwardTime)
    (hu : ∀ᵐ t ∂forwardTime, ∀ᵐ x ∂volume, ((wave t h k + duhamel F t : L2 n) x).re = u t x)
    (hG : ∀ᵐ t ∂forwardTime, ∀ᵐ x ∂volume, (F t x).re = G t x) :
    (∀ᵐ t ∂forwardTime, Integrable (fun x ↦ u t x * testBox ψ (t,x) - G t x * ψ (t,x)) volume) ∧
    Integrable (fun t ↦ ∫ x, u t x * testBox ψ (t,x) - G t x * ψ (t,x)) forwardTime ∧
    (∫ t, ∫ x, u t x * testBox ψ (t,x) - G t x * ψ (t,x) ∂volume ∂forwardTime) =
      ε * ∫ x, g x * ψ (0,x) - f x * testDt ψ (0,x) := by
  obtain ⟨hi,he⟩ := testPairing_forward (complexTest_smooth hψ) (complexTest_compact hc)
    hσ hh hk hF
  have h := (hu.and hG).mono fun t ht ↦
    testPairing_real hψ hc (U := fun r ↦ wave r h k + duhamel F r) (u := u)
      (F := F) (G := G) (t := t) ht.1 ht.2
  obtain ⟨hi',he'⟩ := integral_real_of_ae hi (h.mono fun _ hx ↦ hx.2)
  exact ⟨h.mono fun _ hx ↦ hx.1,hi',he'.symm.trans
    ((congrArg Complex.re he).trans (test_initial_real hψ hc hf hg))⟩

end Strauss.Ten
