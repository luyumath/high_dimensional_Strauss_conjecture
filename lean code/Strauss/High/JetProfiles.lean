module

public import Strauss.High.JetKernel
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Differentiation of the scaled kernels in the time and spatial directions. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {ρ : Space n → ℝ} {j : ℕ} {T : ℝ}

def jetNext (ρ : Space n → ℝ) (j : ℕ) (v : ℝ × Space n) (y : Space n) : ℝ :=
  -((n+j : ℕ) : ℝ) * v.1 * ρ y + fderiv ℝ ρ y (v.2 - v.1 • y)

theorem jetNext_smooth (hρ : ContDiff ℝ ∞ ρ) (j : ℕ) (v : ℝ × Space n) :
    ContDiff ℝ ∞ (jetNext ρ j v) := by
  have hf : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ.fderiv_right (by simp)
  have hv : ContDiff ℝ ∞ (fun y : Space n => v.2 - v.1 • y) := by fun_prop
  exact (contDiff_const.mul hρ).add (hf.clm_apply hv)

theorem jetNext_outside (hs : ∀ y, 1/2 < ‖y‖ → ρ y = 0) (j : ℕ)
    (v : ℝ × Space n) (y : Space n) (hy : 1/2 < ‖y‖) :
    jetNext ρ j v y = 0 := by
  have hz : ρ =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hy)] with a ha
    exact hs a ha
  have hd : fderiv ℝ ρ y = 0 := (hasFDerivAt_zero_of_eventually_const 0 hz).fderiv
  simp [jetNext, hd, hs y hy]

theorem jetScale_pow (m : ℕ) (t : ℝ) :
    (m : ℝ) * t⁻¹^(m-1) * (-(t^2)⁻¹) = -(m : ℝ) * t⁻¹^(m+1) := by
  by_cases hm : m = 0
  · simp [hm]
  rw [← inv_pow, pow_succ]
  linear_combination -(m : ℝ) * t⁻¹ * (pow_sub_one_mul hm t⁻¹)

theorem jetKernel_diff (hρ : ContDiff ℝ ∞ ρ) (j : ℕ)
    (hz : 0 < z.1) (v : ℝ × Space n) :
    fderiv ℝ (jetKernel ρ j) z v = jetKernel (jetNext ρ j v) (j+1) z := by
  have hi := (hasDerivAt_inv hz.ne').comp_hasFDerivAt (𝕜 := ℝ) z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hp := (hasDerivAt_pow (n+j) (z.1⁻¹)).comp_hasFDerivAt (𝕜 := ℝ) z hi
  have hx := hi.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have hd := ((hρ.differentiable (by simp)) (z.1⁻¹ • z.2)).hasFDerivAt.comp z hx
  have h := congrArg (fun A : (ℝ × Space n) →L[ℝ] ℝ => A v) (hp.mul hd).fderiv
  change fderiv ℝ (jetKernel ρ j) z v = _ at h
  rw [h]
  simp only [jetKernel, jetNext, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul,
    map_add, map_sub, map_smul]
  have he : (((fun a : ℝ => a⁻¹) ∘ (Prod.fst : ℝ × Space n → ℝ)) •
    (Prod.snd : ℝ × Space n → Space n)) z = z.1⁻¹ • z.2 := rfl
  rw [he, ← Nat.add_assoc, pow_succ]
  linear_combination v.1 * ρ (z.1⁻¹ • z.2) * jetScale_pow (n+j) z.1

end Strauss.High.Grid
end
