module

public import Strauss.High.PatchPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pointwise lower bound on the closed ball of radius λ at every time of the core. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}

def coreValue (n : ℕ) (b : ℝ) : ℝ :=
  b * Real.exp (-4/3) * (1/2 * (2 : ℝ)^(-((n : ℝ)-2)/2))

theorem coreValue_pos (n : ℕ) (hb : 0 < b) : 0 < coreValue n b := by
  unfold coreValue
  positivity

theorem scaledP_central (hn : 11 ≤ n) (hl : 0 < l) (hB : 0 < B)
    (a R : ℝ) {x : Space n} (hx : ‖x‖ ≤ l) :
    1/2 * (2 : ℝ)^(-((n : ℝ)-2)/2) * l^(-a) ≤ scaledP a B R l x := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hx' : ‖l⁻¹ • x‖ ≤ 1 := by rw [norm_inv_smul hl]; exact (div_le_one hl).mpr hx
  have hu : 1+‖l⁻¹ • x‖^2 ≤ 2 := by nlinarith [norm_nonneg (l⁻¹ • x)]
  have hu' : (2 : ℝ)^(-((n : ℝ)-2)/2) ≤ profileU (l⁻¹ • x) :=
    Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+‖l⁻¹ • x‖^2) hu (by linarith)
  refine le_trans ?_ (scaledP_lower hl hB a R x)
  rw [scaledU, mul_assoc, mul_comm _ (l^(-a))]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by positivity)) (by norm_num)

theorem patch_central (hn : 11 ≤ n) (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R)
    (hL : 0 < L) (hB : 0 < B) (hb : 0 < b) (hl : 0 < l) (hsmall : l ≤ κ*R)
    (a : ℝ) (i : Index n) (ht : t ∈ core L i.1) {x : Space n}
    (hx : x ∈ Metric.closedBall (cubeCenter R i.2) l) :
    coreValue n b * l^(-a) ≤ patchTest hκ hκ' hR hL a B b l i (t,x) := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  let y := x - cubeCenter R i.2
  have h₁ := mul_le_mul_of_nonneg_left ((timeCut_grid hL _).2 t ht) hb.le
  have h₂ := scaledP_central hn hl hB a R hx
  change coreValue n b * l^(-a) ≤ spaceCut hκ R y *
    (b * timeCut (i.1*L) L t * scaledP a B R l y)
  rw [spaceCut_one hκ hR (hx.trans hsmall), one_mul, coreValue, mul_assoc _ (1/2 * _)]
  exact mul_le_mul h₁ h₂ (by positivity) (mul_nonneg hb.le (timeCut_bounds _ _ _).1)

end Strauss.High.Grid
end
