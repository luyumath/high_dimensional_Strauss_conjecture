module

public import Strauss.Ten.SliceMeasure
public import Strauss.Ten.SmoothBlock

/-! Derivatives along a coordinate line and the product rule after localization. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable (i : Fin (n + 1))

theorem slicePoint_affine (z : Space n) :
    slicePoint i z = fun y ↦ slicePoint i z 0 + y • EuclideanSpace.single i 1 := by
  funext y
  simpa only [zero_add] using slicePoint_add i z 0 y

theorem contDiff_slicePoint (z : Space n) : ContDiff ℝ ∞ (slicePoint i z) := by
  rw [slicePoint_affine]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

theorem hasDerivAt_slicePoint (z : Space n) (y : ℝ) :
    HasDerivAt (slicePoint i z) (EuclideanSpace.single i 1) y := by
  rw [slicePoint_affine]
  simpa only [one_smul, id_eq] using
    (((hasDerivAt_id y).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (slicePoint i z 0))

def axisJet (m : ℕ) (g : 𝓢(Space (n + 1), ℂ)) : 𝓢(Space (n + 1), ℂ) :=
  ∂^{fun _ : Fin m ↦ EuclideanSpace.single i (1 : ℝ)} g

theorem iteratedDeriv_slicePoint (g : 𝓢(Space (n + 1), ℂ)) (z : Space n) (m : ℕ) :
    iteratedDeriv m (fun y ↦ g (slicePoint i z y)) = fun y ↦ axisJet i m g (slicePoint i z y) := by
  induction m with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have hd := ((axisJet i m g).differentiable (slicePoint i z y)).hasFDerivAt
    have he := (hd.comp_hasDerivAt y (hasDerivAt_slicePoint i z y)).deriv
    conv_rhs => rw [axisJet, LineDeriv.iteratedLineDerivOp_succ_left, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact he

variable {η : ℝ → ℂ}

theorem compact_sliceWindow (hc : HasCompactSupport η)
    (g : Space (n + 1) → ℂ) (w : SliceBase n) :
    HasCompactSupport (sliceWindow i η g w) :=
  (hc.comp_homeomorph (Homeomorph.subRight (w.1 : ℝ))).mul_right
    (f' := fun y ↦ g (slicePoint i w.2 y))

theorem contDiff_sliceWindow (hη : ContDiff ℝ ∞ η)
    (g : 𝓢(Space (n + 1), ℂ)) (w : SliceBase n) : ContDiff ℝ ∞ (sliceWindow i η g w) :=
  (hη.comp (contDiff_id.sub contDiff_const)).mul ((g.smooth ⊤).comp (contDiff_slicePoint i w.2))

def sliceTest (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (g : 𝓢(Space (n + 1), ℂ)) (w : SliceBase n) : 𝓢(ℝ, ℂ) :=
  (compact_sliceWindow i hc g w).toSchwartzMap (contDiff_sliceWindow i hη g w)

theorem sliceTest_apply (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (g : 𝓢(Space (n + 1), ℂ)) (w : SliceBase n) (y : ℝ) :
    sliceTest i hη hc g w y = sliceWindow i η g w y := rfl

theorem compact_cutoff_deriv (hc : HasCompactSupport η) (j : ℕ) :
    HasCompactSupport (iteratedDeriv j η) := by
  induction j with
  | zero => simpa only [iteratedDeriv_zero] using hc
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem iteratedDeriv_sliceWindow (hη : ContDiff ℝ ∞ η) (g : 𝓢(Space (n + 1), ℂ))
    (m : ℕ) (w : SliceBase n) (y : ℝ) :
    iteratedDeriv m (sliceWindow i η g w) y =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) *
        sliceWindow i (iteratedDeriv j η) (axisJet i (m - j) g) w y := by
  have h1 : ContDiff ℝ ∞ (fun y : ℝ ↦ η (y - w.1)) := hη.comp (contDiff_id.sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun y ↦ g (slicePoint i w.2 y)) :=
    (g.smooth ⊤).comp (contDiff_slicePoint i w.2)
  change iteratedDeriv m ((fun y : ℝ ↦ η (y - w.1)) * (fun y ↦ g (slicePoint i w.2 y))) y = _
  rw [iteratedDeriv_mul (h1.contDiffAt.of_le (by simp)) (h2.contDiffAt.of_le (by simp))]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [iteratedDeriv_comp_sub_const, iteratedDeriv_slicePoint, mul_assoc]
    rfl

end Strauss.Ten
