module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The scalar function evaluated at the squared radius, Section 3.3 (1). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {s : ℝ}

def radiusPower (k s : ℝ) : ℝ := (1 + s)^(-k/2)

theorem radiusPower_smooth (k : ℝ) (hs : 0 < 1 + s) :
    ContDiffAt ℝ 2 (radiusPower k) s :=
  (show ContDiffAt ℝ 2 (fun u : ℝ => 1 + u) s from
    contDiffAt_const.add contDiffAt_id).rpow_const_of_ne hs.ne'

theorem radiusPower_deriv (k : ℝ) (hs : 0 < 1 + s) :
    HasDerivAt (radiusPower k) ((-k/2) * radiusPower (k+2) s) s := by
  have h := ((hasDerivAt_id' s).const_add 1).rpow_const
    (p := -k/2) (Or.inl hs.ne')
  rw [one_mul, show -k/2 - 1 = -(k+2)/2 by ring] at h
  exact h

theorem radiusPower_second (k : ℝ) (hs : 0 < 1 + s) :
    deriv (deriv (radiusPower k)) s = k*(k+2)/4 * radiusPower (k+4) s := by
  have he : deriv (radiusPower k) =ᶠ[𝓝 s] fun t => (-k/2) * radiusPower (k+2) t := by
    filter_upwards [Ioi_mem_nhds (show -1 < s by linarith)] with t ht
    change -1 < t at ht
    exact (radiusPower_deriv k (show 0 < 1+t by linarith)).deriv
  rw [he.deriv_eq, ((radiusPower_deriv (k+2) hs).const_mul (-k/2)).deriv,
    show k+2+2 = k+4 by ring]
  ring

end Strauss.High.Grid
end
