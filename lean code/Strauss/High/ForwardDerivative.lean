module

public import Strauss.High.OneCorrection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Directional derivatives on the forward half-space, including time zero. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {w u : ℝ × Space n → ℝ} {z : ℝ × Space n} {p t r : ℝ}

abbrev forwardDomain (n : ℕ) : Set (ℝ × Space n) := {y | 0 ≤ y.1}

theorem forward_unique (n : ℕ) : UniqueDiffOn ℝ (forwardDomain n) := by
  rw [show forwardDomain n = Ici (0 : ℝ) ×ˢ (univ : Set (Space n)) by
    ext y; simp [forwardDomain]]
  exact (uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ

def forwardD (v : ℝ × Space n) (w : ℝ × Space n → ℝ) (z : ℝ × Space n) : ℝ :=
  fderivWithin ℝ w (forwardDomain n) z v

theorem forwardD_c1 (hw : ContDiffOn ℝ 2 w (forwardDomain n)) (v : ℝ × Space n) :
    ContDiffOn ℝ 1 (forwardD v w) (forwardDomain n) :=
  (hw.fderivWithin (m := 1) (forward_unique n) (by norm_num)).clm_apply contDiffOn_const

theorem forwardD_continuous (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (v : ℝ × Space n) :
    ContinuousOn (forwardD v w) (forwardDomain n) :=
  (hw.continuousOn_fderivWithin (forward_unique n) (by norm_num)).clm_apply continuousOn_const

theorem time_hasDerivWithin (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (ht : 0 ≤ t)
    (x : Space n) : HasDerivWithinAt (fun s => w (s,x)) (forwardD (1,0) w (t,x)) time t := by
  have h : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) time t :=
    (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const (x := t) (c := x))).hasDerivWithinAt
  have hd := (hw.differentiableOn one_ne_zero (t,x) ht).hasFDerivWithinAt
  exact hd.comp_hasDerivWithinAt t h (fun _ hs => hs)

theorem forwardD_initial (hw : ContDiffOn ℝ 1 w (forwardDomain n)) (x : Space n) :
    forwardD (1,0) w (0,x) = derivWithin (fun t => w (t,x)) time 0 :=
  ((time_hasDerivWithin hw le_rfl x).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm

end Strauss.High.Grid
end
