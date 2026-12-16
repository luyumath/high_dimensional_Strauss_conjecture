module

public import Strauss.High.PatchUpper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The nonnegative correction in Section 3.3 for every cylinder of the grid. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

/-- The three estimates are for one test function. The three constants precede all
choices of lengths, centres, the bound on w and the local size of the error. -/
theorem positive_patch (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ δ c C : ℝ, 0 < δ ∧ 0 < c ∧ 0 < C ∧ HasPatches n p (one_lt_of_pConf_lt hp) δ c C := by
  let hp₁ := one_lt_of_pConf_lt hp
  obtain ⟨B,κ,b,τ,hκ,hκ',hB,hb,hk,hτ,_,ho⟩ := patch_point hn hp
  obtain ⟨A,D,hA,hD,hjet⟩ := patch_jet hn hp₁ hκ hκ' hB hk hb
  have hcoef := sliceCoeff_pos (n := n) (by omega) hp₁ hA hD hκ
  refine ⟨κ^(nu n p hp₁)/τ, coreMassCoeff n p b τ, sliceCoeff n p hp₁ A D κ*τ/2^n,
    by positivity, coreMassCoeff_pos n p hb hτ, by positivity, ?_⟩
  intro L R M ξ i hR hRL hm hξ hM hsize
  let l := scale n p hp₁ τ ξ R
  have hL := hR.trans_le hRL
  let u := patchTest hκ hκ' hR hL (alpha p hp₁) B b l i
  obtain ⟨hl,hs,heq,hsupp,hpos,hpt⟩ := ho L R M ξ i hR hRL hm hξ hM hsize
  refine ⟨u,hsupp,hpos,fun t _ x _ => hpt t x,?_,?_⟩
  · intro t ht
    exact patch_low hn hp₁ hκ hκ' hR hL hB hb hl hs i heq ht hpos
  · intro t
    have hz (x : Space n) (hx : 2*κ*R ≤ ‖x - cubeCenter R i.2‖) :
        u (t,x) = 0 ∧ Weak.dt (Weak.dt u) (t,x) = 0 := by
      obtain ⟨h₀,h₁,_⟩ := patch_off_ball hκ hκ' hR hL (alpha p hp₁) B b l i t hx
      exact ⟨h₀,h₁⟩
    exact (patch_upper hn hp hκ hR hl hA hD u t L (cubeCenter R i.2) hpos
      (hjet L R l hR hRL hl hs i t) hz).trans_eq (patch_volume_factor n i.2 hR heq _)

end Strauss.High.Grid
end
