module

public import Strauss.High.AnnularError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The pointwise part of the single-cylinder lemma with ξ/6, with uniform constants. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

theorem patch_point (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    let hp₁ := one_lt_of_pConf_lt hp
    ∃ B κ b τ : ℝ, ∃ hκ : 0 < κ, ∃ hκ' : κ < 1/4,
      0 < B ∧ 0 < b ∧ 5*B*κ^2 ≤ 1 ∧ 0 < τ ∧ τ ≤ 1 ∧
      ∀ L R M ξ : ℝ, ∀ i : Index n, ∀ hR : 0 < R, ∀ hRL : R ≤ L,
        0 ≤ M → 0 < ξ → M^(p-1)*R^2 ≤ 1 →
        ξ*R^(alpha p hp₁ + 2) ≤ κ^(nu n p hp₁)/τ →
        let l := scale n p hp₁ τ ξ R
        let u := patchTest hκ hκ' hR (hR.trans_le hRL) (alpha p hp₁) B b l i
        0 < l ∧ l ≤ κ*R ∧ l^(nu n p hp₁) = τ*ξ*R^n ∧
        tsupport (⇑u) ⊆ outer L i.1 ×ˢ cube R i.2 ∧ (∀ y, 0 ≤ u y) ∧
        ∀ t : ℝ, ∀ x : Space n,
          patchCoeff p * (u (t,x)^p + M^(p-1)*u (t,x)) - ξ/6 ≤ Weak.wave u (t,x) := by
  intro hp₁
  have hν : 0 < nu n p hp₁ := (highIndices n p hn hp).2.2.2.2.2.1
  obtain ⟨B,κ,b,hκ,hκ',hB,hb,hk,hu⟩ := uniform_patch hn hp
  obtain ⟨C₁,_,he⟩ := annular_error hn hp₁ hκ hB hb hk
  obtain ⟨τ,hτ,hτ',hc⟩ := choose_tau C₁
  refine ⟨B,κ,b,τ,hκ,hκ',hB,hb,hk,hτ,hτ',?_⟩
  intro L R M ξ i hR hRL hm hξ hM hsize
  let l := scale n p hp₁ τ ξ R
  obtain ⟨hl,heq,_⟩ := scale_eq hν hτ hξ hR
  have hsmall := scale_le hν hτ hκ hξ hR hsize
  obtain ⟨hs,hpos,hw⟩ := hu R L l M hR hRL hl hsmall hm hM i
  refine ⟨hl,hsmall,heq,hs,hpos,?_⟩
  intro t x
  apply hw t x (ξ/6) (by positivity)
  intro hlo hhi
  exact (he R L l (i.1*L) t hR hl hsmall _ hlo.le hhi.le).trans
    (error_at_scale hν hτ hc hξ hR)

end Strauss.High.Grid
end
