module

public import Strauss.High.SpatialSlices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Wave derivatives on spatial and temporal sections of the closed half-space. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}
variable {w : ℝ × Space n → ℝ}

theorem forward_time_eq (hw : ContDiffOn ℝ 1 w (forwardDomain n))
    (ht : 0 ≤ t) (hc : DifferentiableAt ℝ (fun s => w (s,x)) t) :
    forwardD (1,0) w (t,x) = deriv (fun s => w (s,x)) t :=
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
  ((time_hasDerivWithin hw ht x).derivWithin hu).symm.trans (hc.derivWithin hu)

theorem forward_time_twice (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (ht : 0 ≤ t) (hc : ∀ s ≥ 0, ContDiffAt ℝ 2 (fun y => w (y,x)) s) :
    forwardD (1,0) (forwardD (1,0) w) (t,x) = deriv (deriv (fun y => w (y,x))) t := by
  have he : EqOn (fun s => forwardD (1,0) w (s,x)) (deriv (fun y => w (y,x))) time :=
    fun s hs => forward_time_eq (hw.of_le (by norm_num)) hs
      ((hc s hs).differentiableAt (by norm_num))
  have hu := uniqueDiffOn_Ici (0 : ℝ) t ht
  have hd : DifferentiableAt ℝ (deriv (fun y => w (y,x))) t :=
    ((hc t ht).derivWithin (m := 1) (by norm_num)).differentiableAt_one
  exact ((time_hasDerivWithin (forwardD_c1 hw (1,0)) ht x).derivWithin hu).symm.trans
    ((derivWithin_congr he (he ht)).trans (hd.derivWithin hu))

theorem forward_space_twice (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (ht : 0 ≤ t) (x : Space n) (i : Fin n) :
    forwardD (0,EuclideanSpace.single i 1) (forwardD (0,EuclideanSpace.single i 1) w) (t,x) =
      PDE.partialDeriv i (PDE.partialDeriv i (fun y => w (t,y))) x := by
  have he : PDE.partialDeriv i (fun y => w (t,y)) =
      (fun y => forwardD (0, EuclideanSpace.single i 1) w (t,y)) :=
    funext fun y => slice_fderiv (hw.of_le (by norm_num)) ht y _
  rw [he]
  exact (slice_fderiv (forwardD_c1 hw (0,EuclideanSpace.single i 1)) ht x _).symm

theorem forwardWave_slices (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (ht : 0 ≤ t) (hc : ∀ s ≥ 0, ContDiffAt ℝ 2 (fun y => w (y,x)) s) :
    forwardWave w (t,x) =
      deriv (deriv (fun y => w (y,x))) t - PDE.laplacian (fun y => w (t,y)) x := by
  rw [forwardWave, forward_time_twice hw ht hc, PDE.laplacian]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ => forward_space_twice hw ht x i)

end Strauss.High.Grid
end
