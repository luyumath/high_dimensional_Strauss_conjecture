module

public import Strauss.High.IterationCost
public import PDE.Analysis.MeasureTheory.LpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial norms of compactly supported scalar and vector fields. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V]
variable {f : Space n → V} {a : Space n → ℝ} {d : ℝ}

def compactLp (f : Space n → V) (hf : Continuous f ∧ HasCompactSupport f) (b : ENNReal) :
    Lp V b (volume : Measure (Space n)) :=
  (hf.1.memLp_of_hasCompactSupport hf.2).toLp f

theorem compactLp_ae (hf : Continuous f ∧ HasCompactSupport f) (b : ENNReal) :
    ⇑(compactLp f hf b) =ᵐ[volume] f :=
  MemLp.coeFn_toLp _

theorem compactLp_power (hf : Continuous f ∧ HasCompactSupport f) (hd : 0 < d) :
    ‖compactLp f hf (ENNReal.ofReal d)‖ ^ d = ∫ x, ‖f x‖ ^ d := by
  have h := Lp.norm_rpow_eq_integral (ENNReal.ofReal_ne_zero_iff.mpr hd)
    ENNReal.ofReal_ne_top (compactLp f hf (ENNReal.ofReal d))
  rw [ENNReal.toReal_ofReal hd.le] at h
  exact h.trans (integral_congr_ae ((compactLp_ae hf _).fun_comp fun v : V => ‖v‖ ^ d))

theorem compactLp_nonneg_power (ha : Continuous a ∧ HasCompactSupport a)
    (ha₀ : ∀ x, 0 ≤ a x) (hd : 0 < d) :
    ‖compactLp a ha (ENNReal.ofReal d)‖ ^ d = ∫ x, a x ^ d := by
  refine (norm_toLp_rpow_eq_integral_abs hd
    (ha.1.memLp_of_hasCompactSupport (μ := volume) ha.2)).trans ?_
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [abs_of_nonneg (ha₀ x)])

theorem compactLp_one (ha : Continuous a ∧ HasCompactSupport a) (ha₀ : ∀ x, 0 ≤ a x) :
    ‖compactLp a ha 1‖ = ∫ x, a x := by
  rw [compactLp, Lp.norm_toLp, toReal_eLpNorm, lpNorm_one_eq_integral_norm ha.1.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun x => Real.norm_of_nonneg (ha₀ x))

end Strauss.High.Grid
end
