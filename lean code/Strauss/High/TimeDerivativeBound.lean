module

public import Strauss.High.TimeBump
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound on the first two time derivatives before rescaling in Section 3.3 (2). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid



theorem abs_bound_of_compact {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, ∀ t, |f t| ≤ C := by
  have h : HasCompactSupport (fun t => |f t|) := hs.abs
  obtain ⟨C,hC⟩ := (h.isCompact_range hc.abs).bddAbove
  exact ⟨C, fun t => hC (mem_range_self t)⟩

theorem timeBump_derivatives_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ v, |deriv timeBump v| + |deriv (deriv timeBump) v| ≤ C := by
  have hd := (contDiff_infty_iff_deriv.mp timeBump_smooth).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨A,hA⟩ := abs_bound_of_compact hd.continuous timeBump_compact.deriv
  obtain ⟨B,hB⟩ := abs_bound_of_compact hdd.continuous timeBump_compact.deriv.deriv
  refine ⟨|A|+|B|+1, by positivity, fun v => ?_⟩
  exact (add_le_add ((hA v).trans (le_abs_self A)) ((hB v).trans (le_abs_self B))).trans
    (le_add_of_nonneg_right zero_le_one)

end Strauss.High.Grid
end
