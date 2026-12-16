module

public import Strauss.High.WaveIntegral
public import PDE.Common.Euclidean
import PDE.DistributionTheory.TestFunction.Derivative.Commutation

/-! Space-time derivatives and support of the compact corrections. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak PDE.Common
variable {n : ℕ}

/-- The time coordinate and all n spatial coordinates, with the Euclidean norm. -/
def field (u : SpacetimeTest n) (z : ℝ × Space n) : Space (n+1) :=
  timeSpaceCons (dt u z) (WithLp.toLp 2 fun i => dx i u z)

theorem field_sq (u : SpacetimeTest n) (z : ℝ × Space n) :
    ‖field u z‖^2 = (dt u z)^2 + ∑ i : Fin n, (dx i u z)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [field, timeSpaceCons_zero, timeSpaceCons_succ]

theorem dir_support (u : SpacetimeTest n) (v : ℝ × Space n) :
    tsupport (⇑(TestFunction.lineDerivCLM ℝ v u : SpacetimeTest n)) ⊆ tsupport u := by
  have heq : (⇑(TestFunction.lineDerivCLM ℝ v u : SpacetimeTest n)) =
      fun x => fderiv ℝ u x v :=
    funext (TestFunction.lineDerivCLM_apply_eq_fderiv _ u)
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ v

theorem patch_vanish (u : SpacetimeTest n) {z : ℝ × Space n} (hz : z ∉ tsupport u) :
    u z = 0 ∧ wave u z = 0 ∧ field u z = 0 ∧ dt u z = 0 := by
  have ht : z ∉ tsupport (⇑(dt u)) := fun h => hz (dir_support u (1,0) h)
  have hx (i : Fin n) : z ∉ tsupport (⇑(dx i u)) :=
    fun h => hz (dir_support u (0,EuclideanSpace.single i 1) h)
  have htt : dt (dt u) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => ht (dir_support (dt u) (1,0) h)
  have hxx (i : Fin n) : dx i (dx i u) z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx i
      (dir_support (dx i u) (0,EuclideanSpace.single i 1) h)
  have ht' : dt u z = 0 := image_eq_zero_of_notMem_tsupport ht
  have hx' (i : Fin n) : dx i u z = 0 := image_eq_zero_of_notMem_tsupport (hx i)
  refine ⟨image_eq_zero_of_notMem_tsupport hz, ?_, ?_, ht'⟩
  · simp only [wave, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply,
      htt, hxx, Finset.sum_const_zero, sub_self]
  · apply PiLp.ext
    intro j
    cases j using Fin.cases with
    | zero => simpa only [field, timeSpaceCons_zero, WithLp.ofLp_zero, Pi.zero_apply] using ht'
    | succ i => simpa only [field, timeSpaceCons_succ, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply] using hx' i

theorem field_slice (u : SpacetimeTest n) (t : ℝ) :
    Continuous (fun x => field u (t,x)) ∧ HasCompactSupport (fun x => field u (t,x)) := by
  refine ⟨?_, HasCompactSupport.intro
    (IsCompact.image (show IsCompact (tsupport u) from u.hasCompactSupport) continuous_snd)
    (fun x hx => (patch_vanish u (z := (t,x)) fun h => hx ⟨(t,x), h, rfl⟩).2.2.1)⟩
  have h : Continuous (fun x => (field u (t,x)).ofLp) := by
    apply continuous_pi
    intro j
    cases j using Fin.cases with
    | zero => simpa only [field, timeSpaceCons_zero] using (test_slice (dt u) t).1
    | succ i =>
      simpa only [field, timeSpaceCons_succ, WithLp.ofLp_toLp] using (test_slice (dx i u) t).1
  exact (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp h

end Strauss.High.Grid
end
