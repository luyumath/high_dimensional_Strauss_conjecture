module

public import Strauss.Ten.DuhamelCone
public import Strauss.Ten.RealWeak

/-! Lemma 5.A11. The full Green identity also records the terminal boundary for arbitrary tests. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ T : ℝ} {F : ℝ → L2 n}

theorem duhamel_test (hσ : 0 ≤ σ) (hT : 0 ≤ T)
    (hF : IntegrableHs σ F (closedTime 0 T))
    {φ : ℝ × Space n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (testPairing hφ hc (duhamel F) F) (closedTime 0 T) ∧
    (∫ t, testPairing hφ hc (duhamel F) F t ∂closedTime 0 T) =
      inner ℂ (testCurve (testDt_smooth hφ) (testDt_compact hc) T) (duhamel F T) -
      inner ℂ (testCurve hφ hc T) (duhamelVelocity F T) := by
  have hb := (testCurve_continuous (testBox_smooth hφ) (testBox_compact hc)).continuousOn
    (s := Icc 0 T)
  have hf := integrable_of_integrableHs hσ hF
  exact ⟨(time_inner_integrable hb (duhamel_time_integrable hT hf)).sub
    (time_inner_integrable (testCurve_continuous hφ hc).continuousOn hf),
    duhamel_green hσ hT hF (testCurve_equation hφ hc _) hb⟩

/-- The integral has a unique continuous representative on the closed slab.
The test and its first time derivative need only vanish at the final time. -/
theorem duhamelTrace [Fact (0 < n)] (hσ : 0 ≤ σ) (hT : 0 < T)
    (hF : IntegrableHs σ F (closedTime 0 T)) :
    HasTimeTrace σ (duhamel F) (duhamelVelocity F) (Icc 0 T) ∧
    ContDiffOn ℝ 1 (fun t ↦ hsValue σ (duhamel F t)) (Icc 0 T) ∧
    (duhamel F 0 = 0 ∧ duhamelVelocity F 0 = 0) ∧
    (∀ U : ℝ → L2 n, ContinuousOn U (Icc 0 T) → U =ᵐ[closedTime 0 T] duhamel F →
      EqOn U (duhamel F) (Icc 0 T)) ∧
    (∀ {φ : ℝ × Space n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      testCurve hφ hc T = 0 → testCurve (testDt_smooth hφ) (testDt_compact hc) T = 0 →
      Integrable (testPairing hφ hc (duhamel F) F) (closedTime 0 T) ∧
      (∫ t, testPairing hφ hc (duhamel F) F t ∂closedTime 0 T) = 0) ∧
    (∀ R : ℝ, 0 < R → (∀ᵐ τ ∂closedTime 0 T, InRadius (R+τ) (⇑(F τ))) →
      ∀ t ∈ Icc 0 T, InRadius (R+t) (⇑(duhamel F t))) := by
  have hd := duhamel_timeTrace hσ hT hF
  refine ⟨hd,duhamel_c1 hσ hT hF,duhamel_initial F,
    fun _ hu he ↦ same_curve hT hu (hd.space_continuous hσ) he,?_,
    fun _ hr hs _ ht ↦ duhamel_radius hσ hr hF hs ht⟩
  intro φ hφ hc hz hz'
  obtain ⟨hi,he⟩ := duhamel_test hσ hT.le hF hφ hc
  rw [hz,hz',inner_zero_left,inner_zero_left,sub_zero] at he
  exact ⟨hi,he⟩

end Strauss.Ten
