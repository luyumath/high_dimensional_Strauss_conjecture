module

public import Strauss.Ten.Iteration
public import Strauss.Ten.DuhamelSub

/-! The weak distance between iterates with the same data, before imposing smallness. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

theorem response_factor {D E M q : ℝ} {x y r : ℝ≥0∞}
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hx : x ≤ ENNReal.ofReal M) (hy : y ≤ ENNReal.ofReal M) :
    ENNReal.ofReal D * (ENNReal.ofReal E * (x+y) ^ q * r) ≤
      ENNReal.ofReal (D * E * (2*M) ^ q) * r := by
  have h : x + y ≤ ENNReal.ofReal (2*M) := by
    rw [two_mul,ENNReal.ofReal_add hM hM]
    exact add_le_add hx hy
  rw [ENNReal.ofReal_mul (mul_nonneg hD hE),ENNReal.ofReal_mul hD,
    ← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two hM) hq,
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_left (mul_le_mul_right (ENNReal.rpow_le_rpow h hq) _) _

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)
variable {M : ℝ} {h k : L2 10}

theorem iteration_difference (hM : 0 ≤ M) (v w : TenBall p h₂ h₃ M)
    {V W : TenPath p h₂ h₃}
    (hv : AEStronglyMeasurable V forwardTime) (hw : AEStronglyMeasurable W forwardTime)
    (hV : Represents forwardTime V (iterateField p h₂ h₃ h k v.val))
    (hW : Represents forwardTime W (iterateField p h₂ h₃ h k w.val)) :
    eLpNorm (V-W) (ENNReal.ofReal p) forwardTime ≤
      ENNReal.ofReal (tenC₀ p h₂ h₃ * tenC₂ p h₂ h₃ * (2*M) ^ (p-1)) * edist v w := by
  have hv' := ball_besov p h₂ h₃ hM v
  have hw' := ball_besov p h₂ h₃ hM w
  have hF := integrable_of_integrableHs (ten_s_pos p h₂ h₃).le
    (ten_force p h₂ h₃ hv' (ball_real p h₂ h₃ v)).1
  have hG := integrable_of_integrableHs (ten_s_pos p h₂ h₃).le
    (ten_force p h₂ h₃ hw' (ball_real p h₂ h₃ w)).1
  have hd := linear_response_sub p h₂ h₃ (ten_low p h₂ h₃) hv hw hV hW hF hG
  rw [ball_edist p h₂ h₃ v w]
  exact hd.trans ((mul_le_mul_right (ten_diff p h₂ h₃ hv' hw') _).trans
    (response_factor (tenC₀_pos p h₂ h₃).le (tenC₂_pos p h₂ h₃).le
      (sub_nonneg.mpr (one_le_two.trans h₂)) hM
      (ball_size p h₂ h₃ hM v) (ball_size p h₂ h₃ hM w)))

end Strauss.Ten
