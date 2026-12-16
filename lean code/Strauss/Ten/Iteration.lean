module

public import Strauss.Ten.DataScale
public import Strauss.Ten.TenBall

/-! The two realizations of the iteration and the strong estimate in §5.3. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {h k : L2 10} {v : TenPath p h₂ h₃} {M : ℝ}

def iteratePath (h k : L2 10) (v : TenPath p h₂ h₃) :=
  linearPath p h₂ h₃ h k (pathForce p h₂ h₃ v)

def iterateField (h k : L2 10) (v : TenPath p h₂ h₃) :=
  linearField h k (pathForce p h₂ h₃ v)

theorem iteration_result (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (hr : AEReal (⇑h)) (hr' : AEReal (⇑k)) (hv : InTenBesov p h₂ h₃ v forwardTime)
    (hvr : realPath v forwardTime) :
    Represents forwardTime (iteratePath p h₂ h₃ h k v) (iterateField p h₂ h₃ h k v) ∧
    realPath (iteratePath p h₂ h₃ h k v) forwardTime ∧
    InTenBesov p h₂ h₃ (iteratePath p h₂ h₃ h k v) forwardTime ∧
    pathSize p h₂ h₃ (iteratePath p h₂ h₃ h k v) forwardTime ≤
      ENNReal.ofReal (tenC₀ p h₂ h₃) *
        linearSize (s p h₂ h₃) h k (pathForce p h₂ h₃ v) := by
  have hF := (ten_force p h₂ h₃ hv hvr).1
  obtain ⟨hrp,hm,hs⟩ := linear_path_bound p h₂ h₃ (ten_high p h₂ h₃) hh hk hF
  exact ⟨hrp,represents_real hrp (linearField_real hr hr'
    (integrable_of_integrableHs (ten_s_pos p h₂ h₃).le hF)
    (pathForce_real p h₂ h₃ hv)),hm,hs⟩

theorem iteration_estimate (hh : MemHs (s p h₂ h₃+1) h) (hk : MemHs (s p h₂ h₃) k)
    (hr : AEReal (⇑h)) (hr' : AEReal (⇑k)) (hM : 0 ≤ M)
    (hd : ENNReal.ofReal (tenC₀ p h₂ h₃) *
      (eHsNorm (s p h₂ h₃+1) h + eHsNorm (s p h₂ h₃) k) = ENNReal.ofReal (M/2))
    (hv : InTenBesov p h₂ h₃ v forwardTime) (hvr : realPath v forwardTime)
    (hvM : pathSize p h₂ h₃ v forwardTime ≤ ENNReal.ofReal M) :
    pathSize p h₂ h₃ (iteratePath p h₂ h₃ h k v) forwardTime ≤
      ENNReal.ofReal (M/2 + tenC₀ p h₂ h₃ * tenC₁ p h₂ h₃ * M ^ p) := by
  have hc := (tenC₀_pos p h₂ h₃).le
  have hc' := (tenC₁_pos p h₂ h₃).le
  have hp := zero_le_two.trans h₂
  apply (iteration_result p h₂ h₃ hh hk hr hr' hv hvr).2.2.2.trans
  rw [linearSize,mul_add,hd,ENNReal.ofReal_add (div_nonneg hM zero_le_two)
    (mul_nonneg (mul_nonneg hc hc') (Real.rpow_nonneg hM p)),
    ENNReal.ofReal_mul (mul_nonneg hc hc'),ENNReal.ofReal_mul hc,mul_assoc,
    ← ENNReal.ofReal_rpow_of_nonneg hM hp]
  exact add_le_add le_rfl (mul_le_mul_right ((ten_force p h₂ h₃ hv hvr).2.trans
    (mul_le_mul_right (ENNReal.rpow_le_rpow hvM hp) _)) _)

end Strauss.Ten
