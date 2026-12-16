module

public import Strauss.High.SpatialLaplacian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both positive terms in (profilelap), including the intermediate bound for H₀. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

theorem profileH_intermediate (hn : 11 ≤ n) (y : Space n) :
    ((n : ℝ)*(n-3) + (n-1)*‖y‖^2)/2 * radialPower ((n : ℝ)+3) y ≤
      -PDE.laplacian profileH y := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hroot : 1 ≤ Real.sqrt (1 + ‖y‖^2) :=
    Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hnn : 0 ≤ (n : ℝ)*(n-2) :=
    mul_nonneg (Nat.cast_nonneg n) (by linarith)
  rw [profileH_laplacian]
  apply mul_le_mul_of_nonneg_right _ (radialPower_pos _ y).le
  linarith only [mul_le_mul_of_nonneg_left hroot hnn]

theorem profileH_lower (hn : 11 ≤ n) (y : Space n) :
    ((n : ℝ)-1)/2 * radialPower ((n : ℝ)+1) y ≤ -PDE.laplacian profileH y := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  refine le_trans ?_ (profileH_intermediate hn y)
  rw [radialPower_shift ((n : ℝ)+1), show (n : ℝ)+1+2 = n+3 by ring, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (radialPower_pos _ y).le
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (show 0 ≤ (n : ℝ)-4 by linarith)]

theorem profileS_lower (hn : 11 ≤ n) (y : Space n) :
    2*((n : ℝ)-4) * profileU y ≤ -PDE.laplacian profileS y := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  rw [profileS_laplacian, profileU, radialPower_shift ((n : ℝ)-2),
    show (n : ℝ)-2+2 = n by ring, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (radialPower_pos _ y).le
  linarith only [mul_nonneg (show 0 ≤ (n : ℝ)-4 by linarith)
    (show 0 ≤ (n : ℝ)-2 by linarith)]

theorem profile_laplacian_bounds {p : ℝ} (hn : 11 ≤ n) (hp : pConf n (by omega) < p)
    (y : Space n) :
    ((n : ℝ)-1)/2 * profileU y ^ p ≤ -PDE.laplacian profileH y ∧
    2*((n : ℝ)-4) * profileU y ≤ -PDE.laplacian profileS y := by
  have hn' : (11 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  exact ⟨(mul_le_mul_of_nonneg_left (profileU_pow hn hp y)
    (by linarith : 0 ≤ ((n : ℝ)-1)/2)).trans (profileH_lower hn y), profileS_lower hn y⟩

end Strauss.High.Grid
end
