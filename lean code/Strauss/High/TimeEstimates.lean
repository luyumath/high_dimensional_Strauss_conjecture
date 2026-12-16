module

public import Strauss.High.TimeCut
public import Strauss.High.TimeLower
public import Strauss.High.TimeDerivativeBound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Both bounds in (cuttime) with constants fixed before choosing a cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



theorem timeArg_deriv (t₀ L t : ℝ) : HasDerivAt (timeArg t₀ L) (1/L) t :=
  (((hasDerivAt_id' t).sub_const t₀).div_const L).sub_const (1/2)

theorem timeCut_first (t₀ L t : ℝ) :
    deriv (timeCut t₀ L) t = deriv timeBump (timeArg t₀ L t) / L := by
  have h := (contDiff_infty_iff_deriv.mp timeBump_smooth).1
  rw [timeCut, ((h (timeArg t₀ L t)).hasDerivAt.comp t (timeArg_deriv t₀ L t)).deriv]
  ring

theorem timeCut_second (t₀ L t : ℝ) :
    deriv (deriv (timeCut t₀ L)) t = deriv (deriv timeBump) (timeArg t₀ L t) / L^2 := by
  have hd := (contDiff_infty_iff_deriv.mp timeBump_smooth).2
  have h := (contDiff_infty_iff_deriv.mp hd).1
  have hc := (h (timeArg t₀ L t)).hasDerivAt.comp t (timeArg_deriv t₀ L t)
  rw [show deriv (timeCut t₀ L) = (fun v => (deriv timeBump ∘ timeArg t₀ L) v / L)
    from funext (timeCut_first t₀ L), (hc.div_const L).deriv]
  ring

theorem timeCut_estimates :
    ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ t₀ L : ℝ, 0 < L → ∀ t : ℝ,
      -A / L^2 * timeCut t₀ L t ≤ deriv (deriv (timeCut t₀ L)) t ∧
      |deriv (timeCut t₀ L) t| + L * |deriv (deriv (timeCut t₀ L)) t| ≤ C/L := by
  obtain ⟨A,hA,ha⟩ := timeBump_lower
  obtain ⟨C,hC,hc⟩ := timeBump_derivatives_bounded
  refine ⟨A,C,hA,hC,fun t₀ L hL t => ?_⟩
  rw [timeCut_first, timeCut_second]
  constructor
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (ha _) (sq_nonneg L)
  · rw [abs_div, abs_div, abs_of_pos hL, abs_of_pos (sq_pos_of_pos hL),
      show ∀ x : ℝ, L * (x / L^2) = x/L from fun x => by field_simp, ← add_div]
    exact div_le_div_of_nonneg_right (hc _) hL.le

end Strauss.High.Grid
end
