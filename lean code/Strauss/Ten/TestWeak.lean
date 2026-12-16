module

public import Strauss.Ten.TestTerminal
public import Strauss.Ten.FreeGreen

/-! The half-line weak identity with both initial traces, for all compact spacetime tests. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {φ : ℝ × Space n → ℂ}
variable (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)

variable {h k g l : L2 n} {F : ℝ → L2 n} {σ T : ℝ}

def testPairing (U F : ℝ → L2 n) (t : ℝ) : ℂ :=
  inner ℂ (testCurve (testBox_smooth hφ) (testBox_compact hc) t) (U t) -
    inner ℂ (testCurve hφ hc t) (F t)

theorem testPairing_integrable (h k : L2 n) (hT : 0 ≤ T) (hf : Integrable F (closedTime 0 T)) :
    Integrable (testPairing hφ hc (fun t ↦ wave t h k + duhamel F t) F) (closedTime 0 T) := by
  have hw : Integrable (fun t ↦ wave t h k) (closedTime 0 T) :=
    (continuous_wave_L2 h k).continuousOn.integrableOn_compact isCompact_Icc
  have hu : Integrable (fun t ↦ wave t h k + duhamel F t) (closedTime 0 T) :=
    hw.add (duhamel_time_integrable hT hf)
  exact (time_inner_integrable (testCurve_continuous (testBox_smooth hφ)
    (testBox_compact hc)).continuousOn hu).sub
      (time_inner_integrable (testCurve_continuous hφ hc).continuousOn hf)

theorem testPairing_forward (hσ : 0 ≤ σ) (hh : HasLap h g) (hk : HasLap k l)
    (hF : IntegrableHs σ F forwardTime) :
    Integrable (testPairing hφ hc (fun t ↦ wave t h k + duhamel F t) F) forwardTime ∧
      (∫ t, testPairing hφ hc (fun r ↦ wave r h k + duhamel F r) F t ∂forwardTime) =
        inner ℂ (testCurve hφ hc 0) k -
        inner ℂ (testCurve (testDt_smooth hφ) (testDt_compact hc) 0) h := by
  obtain ⟨T,hT,hz⟩ := testCurve_terminal hφ hc
  have hFT := hF.restrict_time T
  have he := testPairing_integrable hφ hc h k hT.le (integrable_of_integrableHs hσ hFT)
  have hz' : ∀ t ≥ T, testPairing hφ hc (fun r ↦ wave r h k + duhamel F r) F t = 0 := by
    intro t ht
    rw [testPairing,(hz t ht).2.2,(hz t ht).1,inner_zero_left,inner_zero_left,sub_zero]
  obtain ⟨hi,hi'⟩ := forward_after_zero he hz'
  exact ⟨hi,hi'.trans (mild_green_zero hσ hT.le hh hk hFT (testCurve_equation hφ hc _)
    (testCurve_continuous (testBox_smooth hφ) (testBox_compact hc)).continuousOn
    (hz T le_rfl).1 (hz T le_rfl).2.1)⟩

end Strauss.Ten
