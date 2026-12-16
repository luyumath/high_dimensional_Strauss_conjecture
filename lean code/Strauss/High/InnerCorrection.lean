module

public import Strauss.High.TimeEstimates
public import Strauss.High.ScaledLaplacian
public import Strauss.High.PatchDominance
public import Strauss.High.WaveSections
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Section 3.3 (3). The wave inequality for h_* on the entire ball of radius 2κR. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p A B b κ R L l M : ℝ}

def innerCorrection (a B b R L l t₀ t : ℝ) (x : Space n) : ℝ :=
  b * timeCut t₀ L t * scaledP a B R l x

theorem scaledP_pos (hl : 0 < l) (hB : 0 < B) (a R : ℝ) (x : Space n) :
    0 < scaledP a B R l x :=
  lt_of_lt_of_le (mul_pos (by norm_num) (scaledU_pos hl a x)) (scaledP_lower hl hB a R x)

theorem innerCorrection_nonneg (hl : 0 < l) (hB : 0 < B) (hb : 0 < b)
    (a R L t₀ t : ℝ) (x : Space n) :
    0 ≤ innerCorrection a B b R L l t₀ t x :=
  mul_nonneg (mul_nonneg hb.le (timeCut_bounds _ _ _).1) (scaledP_pos hl hB a R x).le

theorem wave_innerCorrection (a B b R L l t₀ t : ℝ) (x : Space n) :
    TauCeti.waveOp (innerCorrection a B b R L l t₀) t x =
      b * (deriv (deriv (timeCut t₀ L)) t * scaledP a B R l x -
        timeCut t₀ L t * PDE.laplacian (scaledP a B R l) x) :=
  wave_product b (timeCut t₀ L) ((scaledP_smooth a B R l).of_le (by norm_num)) t x

theorem innerCorrection_bound (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (hA : 0 < A) (hB : 0 < B) (hB' : 2*A + 2*patchCoeff p ≤ 2*((n : ℝ)-4)*B)
    (hκ : 5*B*κ^2 ≤ 1) (hb : 0 < b)
    (hb' : (2 : ℝ)^p * patchCoeff p * b^(p-1) ≤ ((n : ℝ)-1)/2)
    (hR : 0 < R) (hRL : R ≤ L) (hl : 0 < l) (hsmall : l ≤ κ*R)
    (hm : 0 ≤ M) (hM : M^(p-1)*R^2 ≤ 1) (t₀ t : ℝ)
    (hd : -A / L^2 * timeCut t₀ L t ≤ deriv (deriv (timeCut t₀ L)) t)
    {x : Space n} (hx : ‖x‖ ≤ 2*κ*R) :
    let a := alpha p (one_lt_of_pConf_lt hp)
    let f := innerCorrection (n := n) a B b R L l t₀
    patchCoeff p * (f t x ^ p + M^(p-1) * f t x) ≤ TauCeti.waveOp f t x := by
  dsimp only
  let a := alpha p (one_lt_of_pConf_lt hp)
  obtain ⟨_,hzu,hD⟩ := scaled_profile_bounds hn hp hB hκ hR hl hsmall hx
  obtain ⟨hv,hv'⟩ := timeCut_bounds t₀ L t
  have hz := (scaledP_pos hl hB a R x).le
  have hu := (scaledU_pos hl a x).le
  have h₁ := spatial_gain hR hRL hA hv hz hzu hd hD
  have h₂ := patch_dominance (one_lt_of_pConf_lt hp) hR hB' hb hb' hm hM hv hv' hu hz hzu
  rw [wave_innerCorrection]
  refine h₂.trans ?_
  rw [mul_assoc b (timeCut t₀ L t)]
  apply mul_le_mul_of_nonneg_left _ hb.le
  rw [mul_neg (timeCut t₀ L t), ← sub_eq_add_neg] at h₁
  exact h₁

end Strauss.High.Grid
end
