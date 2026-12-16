module

public import Strauss.Ten.LocalPower

/-! A fixed real cutoff and exact equality of the five samples on each unit cell. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Metric
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

def windowBump : ContDiffBump ((5:ℝ)/2) := ⟨5/2, 7/2, by norm_num, by norm_num⟩

def window (y : ℝ) : ℂ := (windowBump y : ℂ)

theorem window_smooth : ContDiff ℝ ∞ window :=
  Complex.ofRealCLM.contDiff.comp windowBump.contDiff

theorem window_compact : HasCompactSupport window :=
  windowBump.hasCompactSupport.comp_left (g := Complex.ofReal) rfl

theorem window_one {y : ℝ} (hy : y ∈ Icc (0:ℝ) 5) : window y = 1 := by
  unfold window
  rw [windowBump.one_of_mem_closedBall, Complex.ofReal_one]
  rw [mem_closedBall, Real.dist_eq, abs_le]
  change -(5/2:ℝ) ≤ _ ∧ _ ≤ 5/2
  constructor <;> linarith [hy.1,hy.2]

theorem window_support : Function.support window ⊆ Icc (-1:ℝ) 6 := by
  intro y hy
  have he : y ∈ Function.support (⇑windowBump) := by
    intro h
    exact hy (by rw [window,h,Complex.ofReal_zero])
  rw [windowBump.support_eq, mem_ball, Real.dist_eq, abs_lt] at he
  change -(7/2:ℝ) < _ ∧ _ < 7/2 at he
  constructor <;> linarith [he.1,he.2]

def unitCell (k : ℤ) := Ico (k:ℝ) (k+1)

variable (i : Fin (n+1))

def localSlice (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) : 𝓢(ℝ, ℂ) :=
  sliceTest i window_smooth window_compact v w

theorem localSlice_apply (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) (y : ℝ) :
    localSlice i v w y = window (y - w.1) * v (slicePoint i w.2 y) := rfl

theorem localSlice_real {v : 𝓢(Space (n+1), ℂ)} (hv : RealValued (⇑v)) (w : SliceBase n) :
    RealValued (⇑(localSlice i v w)) := by
  intro y
  rw [localSlice_apply, Complex.mul_im, hv, window, Complex.ofReal_im]
  ring

theorem localSlice_support (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) :
    Function.support (⇑(localSlice i v w)) ⊆ Icc ((w.1:ℝ)-1) ((w.1:ℝ)-1+7) := by
  intro y hy
  have hm : y - w.1 ∈ Function.support window := by
    intro h
    exact hy (by rw [localSlice_apply, h, zero_mul])
  have ht := window_support hm
  constructor <;> linarith [ht.1,ht.2]

theorem localSlice_eq (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n)
    {y : ℝ} (hy : y ∈ Icc (w.1:ℝ) (w.1+5)) :
    localSlice i v w y = v (slicePoint i w.2 y) := by
  rw [localSlice_apply, window_one, one_mul]
  constructor <;> linarith [hy.1, hy.2]

theorem localSlice_fourth (v : 𝓢(Space (n+1), ℂ)) (w : SliceBase n) (p : ℝ)
    {y h : ℝ} (hy : y ∈ unitCell w.1) (hh : h ∈ Ioo (0:ℝ) 1) :
    Rd.higherDiff 4 h (powerValue p ∘ ⇑(localSlice i v w)) y =
      Rd.higherDiff 4 (h • EuclideanSpace.single i 1) (powerValue p ∘ ⇑v) (slicePoint i w.2 y) := by
  rw [Rd.higherDiff_def, Rd.higherDiff_def, Rd.higherDiff_apply, Rd.higherDiff_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hb := fourth_step_bounds hh (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hs : y + (j:ℝ)*h ∈ Icc (w.1:ℝ) (w.1+5) := by
    constructor <;> linarith [hy.1,hy.2,hb.1,hb.2]
  rw [smul_eq_mul, Function.comp_apply, localSlice_eq i v w hs, slicePoint_add, mul_smul,
    Function.comp_apply]

end Strauss.Ten
