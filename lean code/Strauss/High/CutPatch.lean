module

public import Strauss.High.UniformInner
public import Strauss.High.Comparison
import Mathlib.Tactic.Linarith

/-! The translated nonnegative cut-off correction on a mesh cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {κ B b R L l : ℝ}

def cubeCenter (R : ℝ) (z : Fin n → ℤ) : Space n :=
  WithLp.toLp 2 (fun j => 2 * R * (z j : ℝ))

def cutPatch (hκ : 0 < κ) (a B b R L l : ℝ) (i : Index n) (y : ℝ × Space n) : ℝ :=
  spaceCut hκ R (y.2 - cubeCenter R i.2) *
    innerCorrection a B b R L l (i.1*L) y.1 (y.2 - cubeCenter R i.2)

theorem cutPatch_smooth (hκ : 0 < κ) (a B b R L l : ℝ) (i : Index n) :
    ContDiff ℝ ∞ (cutPatch hκ a B b R L l i) := by
  have hx : ContDiff ℝ ∞ (fun y : ℝ × Space n => y.2 - cubeCenter R i.2) :=
    contDiff_snd.sub contDiff_const
  exact ((spaceCut_smooth hκ R).comp hx).mul
    ((contDiff_const.mul ((timeCut_smooth (i.1*L) L).comp contDiff_fst)).mul
      ((scaledP_smooth a B R l).comp hx))

theorem cutPatch_nonneg (hκ : 0 < κ) (hB : 0 < B) (hb : 0 < b) (hl : 0 < l)
    (a R L : ℝ) (i : Index n) (y : ℝ × Space n) :
    0 ≤ cutPatch hκ a B b R L l i y :=
  mul_nonneg (spaceCut_bounds hκ _ _).1 (innerCorrection_nonneg hl hB hb _ _ _ _ _ _)

theorem spaceCut_inside (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R)
    {x : Space n} {z : Fin n → ℤ}
    (hx : x - cubeCenter R z ∈ tsupport (spaceCut hκ R)) : x ∈ cube R z := by
  have h := spaceCut_tsupport hκ hR hx
  rw [Metric.mem_ball, dist_zero_right] at h
  intro j
  have hn : |x j - 2 * R * (z j : ℝ)| ≤ ‖x - cubeCenter R z‖ :=
    PiLp.norm_apply_le (x - cubeCenter R z) j
  exact hn.trans_lt (h.trans (mul_lt_of_lt_one_left hR (by linarith)))

theorem cutPatch_tsupport (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) :
    tsupport (cutPatch hκ a B b R L l i) ⊆ outer L i.1 ×ˢ cube R i.2 := by
  have h : tsupport (cutPatch hκ a B b R L l i) ⊆
      tsupport (timeCut (i.1*L) L) ×ˢ
        ((fun x => x - cubeCenter R i.2) ⁻¹' tsupport (spaceCut hκ R)) := by
    apply closure_minimal _
      ((isClosed_tsupport _).prod ((isClosed_tsupport _).preimage
        (continuous_id.sub continuous_const)))
    intro y hy
    refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
    · intro ht
      exact hy (by simp only [cutPatch, innerCorrection, ht, mul_zero, zero_mul])
    · intro hx
      change spaceCut hκ R (y.2 - cubeCenter R i.2) = 0 at hx
      exact hy (by simp only [cutPatch, hx, zero_mul])
  exact fun y hy => ⟨(timeCut_grid hL _).1 (h hy).1, spaceCut_inside hκ hκ' hR (h hy).2⟩

def patchTest (hκ : 0 < κ) (hκ' : κ < 1/4) (hR : 0 < R) (hL : 0 < L)
    (a B b l : ℝ) (i : Index n) : SpacetimeTest n :=
  ⟨cutPatch hκ a B b R L l i, cutPatch_smooth hκ a B b R L l i,
    (cylinder_compact L R i).of_isClosed_subset (isClosed_tsupport _)
      ((cutPatch_tsupport hκ hκ' hR hL a B b l i).trans
        (prod_mono (outer_closed L _) (cube_subset R _))), subset_univ _⟩

end Strauss.High.Grid
end
