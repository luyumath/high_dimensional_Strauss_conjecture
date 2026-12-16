module

public import Strauss.High.JetAverage
public import PDE.Analysis.Convolution.ParameterDerivative
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The scaled kernels and their space-time convolution on positive time strips. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {ρ : Space n → ℝ} {j : ℕ} {T : ℝ}

open scoped Convolution

def jetKernel (ρ : Space n → ℝ) (j : ℕ) (z : ℝ × Space n) : ℝ :=
  (z.1⁻¹) ^ (n+j) * ρ (z.1⁻¹ • z.2)

def jetConv (ρ : Space n → ℝ) (j : ℕ) (G : Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  ((fun y => jetKernel ρ j (z.1,y)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) z.2

theorem jetConv_rescale (ρ : Space n → ℝ) (j : ℕ) (G : Space n → ℝ)
    (ht : 0 < t) (x : Space n) :
    jetConv ρ j G (t,x) = (t⁻¹)^j * ∫ y, ρ y * G (x - t • y) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Space n))
    (fun y => ρ y * G (x - t • y)) ht.le
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  simp only [smul_inv_smul₀ ht.ne', hn, smul_eq_mul] at h
  unfold jetConv
  rw [convolution_mul]
  simp only [jetKernel, mul_assoc, integral_const_mul, h]
  rw [pow_add, ← mul_assoc, mul_right_comm _ (t⁻¹ ^ j) (t ^ n), ← mul_pow, inv_mul_cancel₀ ht.ne',
    one_pow, one_mul]

theorem jetConv_average (G : Space n → ℝ) (ht : 0 < t) (x : Space n) :
    jetConv jetRho 0 G (t,x) = jetAverage G (t,x) := by
  rw [jetConv_rescale _ _ _ ht, pow_zero, one_mul]
  rfl

theorem jetKernel_smooth (hρ : ContDiff ℝ ∞ ρ) (j : ℕ) (hz : 0 < z.1) :
    ContDiffAt ℝ ∞ (jetKernel ρ j) z := by
  have hi : ContDiffAt ℝ ∞ (fun u : ℝ × Space n => u.1⁻¹) z :=
    contDiffAt_fst.inv hz.ne'
  exact (hi.pow _).mul (hρ.contDiffAt.comp z (hi.smul contDiffAt_snd))

theorem jetKernel_strip (hρ : ContDiff ℝ ∞ ρ) (j : ℕ) (T : ℝ) :
    ContDiffOn ℝ ∞ (jetKernel ρ j) (Ioo 0 T ×ˢ univ) :=
  fun _ h => (jetKernel_smooth hρ j h.1.1).contDiffWithinAt

theorem jetKernel_outside (hs : ∀ y, 1 ≤ ‖y‖ → ρ y = 0) (j : ℕ)
    (ht : t ∈ Ioo 0 T) (hy : y ∉ closedBall (0 : Space n) T) :
    jetKernel ρ j (t,y) = 0 := by
  have hty : t < ‖y‖ := ht.2.trans (not_le.mp (mt mem_closedBall_zero_iff.mpr hy))
  have hl : 1 ≤ ‖t⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1), le_inv_mul_iff₀ ht.1,
      mul_one]
    exact hty.le
  simp [jetKernel, hs _ hl]

end Strauss.High.Grid
end
