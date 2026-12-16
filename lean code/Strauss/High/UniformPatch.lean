module

public import Strauss.High.CutEstimate

/-! Uniform constants and pointwise control up to the remaining annular estimate in Section 3.3 (4). -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p : ℝ}

theorem uniform_patch (hn : 11 ≤ n) (hp : pConf n (by omega) < p) :
    ∃ B κ b : ℝ, ∃ hκ : 0 < κ, ∃ hκ' : κ < 1/4, 0 < B ∧ 0 < b ∧ 5*B*κ^2 ≤ 1 ∧
      ∀ R L l M : ℝ, ∀ hR : 0 < R, ∀ hRL : R ≤ L, 0 < l → l ≤ κ*R →
        0 ≤ M → M^(p-1)*R^2 ≤ 1 → ∀ i : Index n,
        let a := alpha p (one_lt_of_pConf_lt hp)
        let u := patchTest hκ hκ' hR (hR.trans_le hRL) a B b l i
        let f := innerCorrection (n := n) a B b R L l (i.1*L)
        tsupport (⇑u) ⊆ outer L i.1 ×ˢ cube R i.2 ∧ (∀ y, 0 ≤ u y) ∧
        ∀ t : ℝ, ∀ x : Space n, ∀ d : ℝ, 0 ≤ d →
          let y := x - cubeCenter R i.2
          (κ*R < ‖y‖ → ‖y‖ < 2*κ*R → |cutError (spaceCut hκ R) (f t) y| ≤ d) →
          patchCoeff p * (u (t,x)^p + M^(p-1)*u (t,x)) - d ≤ Weak.wave u (t,x) := by
  obtain ⟨_,_,B,κ,b,_,_,hB,hκ,hκ',hb,_,hk,_,_,hw⟩ := uniform_inner hn hp
  refine ⟨B,κ,b,hκ,hκ',hB,hb,hk,?_⟩
  intro R L l M hR hRL hl hsmall hm hM i
  let a := alpha p (one_lt_of_pConf_lt hp)
  have hL := hR.trans_le hRL
  refine ⟨cutPatch_tsupport hκ hκ' hR hL a B b l i, cutPatch_nonneg hκ hB hb hl a R L i, ?_⟩
  intro t x d hd _y herr
  have he := cutError_control hκ hR (innerCorrection a B b R L l (i.1*L) t)
    (x - cubeCenter R i.2) hd herr
  exact (sub_le_sub_left he _).trans
    (patchTest_wave (M := M) (one_lt_of_pConf_lt hp) hκ hκ' hR hL hB hb hl a i t x
      (hw R L l M hR hRL hl hsmall hm hM (i.1*L) t))

end Strauss.High.Grid
end
