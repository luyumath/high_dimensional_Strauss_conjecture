module

public import Strauss.High.CoreMass
public import PDE.FDeriv.PartialDeriv.Transforms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation, support and derivatives of the actual patch. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}

open Strauss.Weak

theorem patch_off_ball (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) (t : ℝ) {x : Space n} (hx : 2*κ*R ≤ ‖x - cubeCenter R i.2‖) :
    let u := patchTest hκ hκ' hR hL a B b l i
    u (t,x) = 0 ∧ dt (dt u) (t,x) = 0 ∧ field u (t,x) = 0 := by
  intro u
  have hs : tsupport (⇑u) ⊆ (fun y => y.2 - cubeCenter R i.2) ⁻¹'
      tsupport (spaceCut hκ R) := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_snd.sub continuous_const))
    intro y hy
    apply subset_tsupport
    intro hz
    apply hy
    change spaceCut hκ R (y.2 - cubeCenter R i.2) = 0 at hz
    change spaceCut hκ R (y.2 - cubeCenter R i.2) * _ = 0
    rw [hz, zero_mul]
  have hz : (t,x) ∉ tsupport u := by
    intro hy
    have ha := spaceCut_tsupport hκ hR (hs hy)
    rw [Metric.mem_ball, dist_zero_right] at ha
    exact not_lt.mpr hx ha
  have hd : (t,x) ∉ tsupport (⇑(dt u)) := fun h => hz (dir_support u (1,0) h)
  exact ⟨(patch_vanish u hz).1, (patch_vanish (dt u) hd).2.2.2, (patch_vanish u hz).2.2.1⟩

theorem patch_time_derivs (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) (t : ℝ) (x : Space n) :
    let u := patchTest hκ hκ' hR hL a B b l i
    let y := x - cubeCenter R i.2
    let v := timeCut (i.1*L) L
    let c := spaceCut hκ R y * b * scaledP a B R l y
    dt u (t,x) = c * deriv v t ∧ dt (dt u) (t,x) = c * deriv (deriv v) t := by
  intro u y v c
  have he : (fun s => u (s,x)) = fun s => c * v s := by
    ext s
    change spaceCut hκ R y * (b * v s * scaledP a B R l y) = c * v s
    dsimp only [c]
    ring
  rw [← (hasDerivAt_time u t x).deriv, dt_dt_apply, he]
  simp only [deriv_const_mul_field', and_self]

theorem patch_space_derivs (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) (t : ℝ) (x : Space n) (j : Fin n) :
    let u := patchTest hκ hκ' hR hL a B b l i
    let y := x - cubeCenter R i.2
    let f := innerCorrection (n := n) a B b R L l (i.1*L) t
    dx j u (t,x) = PDE.partialDeriv j (spaceCut hκ R) y * f y +
      spaceCut hκ R y * PDE.partialDeriv j f y := by
  intro u y f
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (scaledP_smooth a B R l)
  rw [dx_apply]
  let g := fun z : Space n => spaceCut hκ R z * f z
  change PDE.partialDeriv j (fun z => g (z - cubeCenter R i.2)) x = _
  rw [PDE.partialDeriv_comp_sub]
  exact PDE.partialDeriv_mul ((spaceCut_smooth hκ R).differentiable (by simp) y)
    (hf.differentiable (by simp) y)

end Strauss.High.Grid
end
