module

public import Strauss.Ten.IntegralPath

/-! Existence for the integral equation on the full half-line with the bounds in (5.17) and (1.9). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

def IsPicardLimit (h k : L2 10) (hM : 0 ≤ M) (u : TenBall p h₂ h₃ M) : Prop :=
  ∃ A : TenBall p h₂ h₃ M → TenBall p h₂ h₃ M, IsBallMap p h₂ h₃ h k A ∧
    Function.IsFixedPt A u ∧
    Tendsto (fun j : ℕ ↦ A^[j] (ballZero p h₂ h₃ hM)) atTop (𝓝 u)

theorem ten_mild {f g : L2 10} {ε : ℝ}
    (hf : MemHs (s p h₂ h₃+1) f) (hg : MemHs (s p h₂ h₃) g)
    (hr : AEReal (⇑f)) (hr' : AEReal (⇑g)) (he : 0 < ε) (he' : ε < tenEpsilon p h₂ h₃ f g) :
    ∃ (hM : 0 ≤ tenRadius p h₂ h₃ ε f g)
      (u : TenBall p h₂ h₃ (tenRadius p h₂ h₃ ε f g)),
      IsIntegralPath p h₂ h₃ ((ε : ℂ) • f) ((ε : ℂ) • g) u.val forwardTime ∧
      IsPicardLimit p h₂ h₃ ((ε : ℂ) • f) ((ε : ℂ) • g) hM u ∧
      pathSize p h₂ h₃ u.val forwardTime ≤ ENNReal.ofReal (tenRadius p h₂ h₃ ε f g) ∧
      spacetimeSize p h₂ h₃ (iterateField p h₂ h₃ ((ε : ℂ) • f) ((ε : ℂ) • g) u.val) ≤
        ENNReal.ofReal (tenCp p h₂ h₃ * ε * dataSize (s p h₂ h₃) f g) := by
  obtain ⟨hM,hm⟩ := tenRadius_le p h₂ h₃ he he'
  obtain ⟨A,u,hA,hu,ht,heq,hn⟩ :=
    ten_fixedPoint p h₂ h₃ (memHs_real_smul hf ε) (memHs_real_smul hg ε)
      (AEReal_smul hr ε) (AEReal_smul hr' ε) hM hm (scaled_half p h₂ h₃ hf hg he.le)
  have hb := ball_besov p h₂ h₃ hM u
  exact ⟨hM,u,⟨hb,ball_real p h₂ h₃ u,heq⟩,⟨A,hA,hu,ht⟩,hn,
    ten_bound p h₂ h₃ hb heq hn⟩

end Strauss.Ten
