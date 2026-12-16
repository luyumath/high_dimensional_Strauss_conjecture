module

public import Strauss.High.Pointwise
public import Strauss.High.Indices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choice of K, B₁ and κ in Section 3.3. All precede the choice of a cylinder. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p A B : ℝ}

theorem patchCoeff_pos (hp : 1 < p) : 0 < patchCoeff p :=
  mul_pos (by positivity) (zero_lt_one.trans_le (coeffs hp).2.1)

theorem choose_profile_coeff (hn : 11 ≤ n) (hp : 1 < p) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ 2*A + 2*patchCoeff p ≤ 2*((n : ℝ)-4)*B := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hd : 0 < 2*((n : ℝ)-4) := by linarith
  have hk := patchCoeff_pos hp
  refine ⟨(2*A + 2*patchCoeff p)/(2*((n : ℝ)-4)), div_pos (by positivity) hd, ?_⟩
  rw [mul_div_cancel₀ _ hd.ne']

theorem choose_kappa (hB : 0 < B) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1/4 ∧ 5*B*κ^2 ≤ 1 := by
  let κ : ℝ := min (1/8) (1/(5*B))
  have hk : 0 < κ := lt_min (by norm_num) (by positivity)
  have hk' : κ ≤ 1/8 := min_le_left _ _
  have hBk : 5*B*κ ≤ 1 := (le_div_iff₀' (by positivity : 0 < 5*B)).mp (min_le_right _ _)
  refine ⟨κ, hk, by linarith, ?_⟩
  calc
    _ = 5*B*κ*κ := by ring
    _ ≤ 1*κ := mul_le_mul_of_nonneg_right hBk hk.le
    _ ≤ 1 := by linarith

end Strauss.High.Grid
end
