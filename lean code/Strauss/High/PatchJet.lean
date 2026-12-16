module

public import Strauss.High.JetBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two uniform pointwise estimates before integration in Section 3.3 (5). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {l R L κ B b p t : ℝ}

open Strauss.Weak

theorem patch_space_bound (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hκ' : κ < 1/4)
    (hR : 0 < R) (hL : 0 < L) (hl : 0 < l) (hs : l ≤ κ*R)
    (hB : 0 < B) (hk : 5*B*κ^2 ≤ 1) (hb : 0 < b)
    (i : Index n) (t : ℝ) (x : Space n) (hx : ‖x - cubeCenter R i.2‖ ≤ 2*κ*R)
    {D : ℝ} (hD : 0 < D) (j : Fin n)
    (hθ : |PDE.partialDeriv j (spaceCut hκ R) (x - cubeCenter R i.2)| ≤ D/R) :
    let u := patchTest hκ hκ' hR hL (alpha p hp) B b l i
    let r := regRadius l (x - cubeCenter R i.2)
    |dx j u (t,x)| ≤ (2*b*D+3*n*b)*l^(nu n p hp) * r^(1-(n : ℝ)) := by
  intro u r
  let y := x - cubeCenter R i.2
  have hr : 0 < r := regRadius_pos hl y
  have hrR : r ≤ R := (regRadius_upper hR hl hκ' hs hx).2
  have h₀ : |spaceCut hκ R y| ≤ 1 := by
    obtain ⟨h,h'⟩ := spaceCut_bounds hκ R y
    exact (abs_of_nonneg h).trans_le h'
  obtain ⟨hf,hf'⟩ := innerCorrection_jet hn hp hB hb hk hR hl hs hx L (i.1*L) t
  dsimp only [u]
  rw [patch_space_derivs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul hθ hf (abs_nonneg _) (by positivity))
    (mul_le_mul h₀ (hf' j) (abs_nonneg _) zero_le_one)).trans ?_
  have hu := mul_le_mul_of_nonneg_left (radial_div_bound n hr hrR)
    (by positivity : 0 ≤ 2*b*D*l^(nu n p hp))
  calc
    _ = 2*b*D*l^(nu n p hp)*(r^(2-(n : ℝ))/R) +
        3*n*b*l^(nu n p hp)*r^(1-(n : ℝ)) := by dsimp only [r]; ring
    _ ≤ _ := (add_le_add_left hu _).trans_eq (by ring)

theorem patch_jet (hn : 11 ≤ n) (hp : 1 < p) (hκ : 0 < κ) (hκ' : κ < 1/4)
    (hB : 0 < B) (hk : 5*B*κ^2 ≤ 1) (hb : 0 < b) :
    ∃ A D : ℝ, 0 < A ∧ 0 < D ∧
      ∀ L R l : ℝ, ∀ hR : 0 < R, ∀ hRL : R ≤ L, 0 < l → l ≤ κ*R →
      ∀ i : Index n, ∀ t : ℝ, ∀ x : Space n,
      let u := patchTest hκ hκ' hR (hR.trans_le hRL) (alpha p hp) B b l i
      let r := regRadius l (x - cubeCenter R i.2)
      u (t,x) + L^2*|dt (dt u) (t,x)| ≤ A*l^(nu n p hp)*r^(2-(n : ℝ)) ∧
      ‖field u (t,x)‖ ≤ D*l^(nu n p hp)*r^(1-(n : ℝ)) := by
  obtain ⟨_,C,_,hC,hc⟩ := timeCut_estimates
  obtain ⟨E,hE,he⟩ := theta_derivatives n hκ
  refine ⟨2*b*(1+C), Real.sqrt ((n : ℝ)+1) * (2*b*C+(2*b*E+3*n*b)),
    by positivity, by positivity, ?_⟩
  intro L R l hR hRL hl hs i t x u r
  have hL := hR.trans_le hRL
  have hr : 0 < r := regRadius_pos hl _
  by_cases hx : ‖x - cubeCenter R i.2‖ ≤ 2*κ*R
  · obtain ⟨h₁,h₂⟩ := patch_time_bound hn hp hκ hκ' hR hRL hl hs hB hk hb i t x hx
      hC (hc _ L hL t).2
    refine ⟨h₁,?_⟩
    have hx' := fun j => patch_space_bound hn hp hκ hκ' hR hL hl hs hB hk hb i t x hx
      hE j ((he R hR _).1 j)
    exact (norm_field_bound u (t,x) h₂ hx' (by dsimp only [r] at hr; positivity)).trans_eq
      (by dsimp only [r]; ring)
  · obtain ⟨h₀,h₁,h₂⟩ := patch_off_ball hκ hκ' hR hL (alpha p hp) B b l i t (le_of_not_ge hx)
    dsimp only [u]
    rw [h₀,h₁,h₂,abs_zero,norm_zero,mul_zero,add_zero]
    constructor <;> positivity

end Strauss.High.Grid
end
