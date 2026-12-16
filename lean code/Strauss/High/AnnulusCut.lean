module

public import Strauss.High.DyadicSeries
public import Strauss.High.ConeCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A smooth nonnegative cutoff supported strictly inside the radial annulus (1/2,2). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {s d y v r t N a b R k D ℓ μ A C : ℝ} {j : ℤ}

def annulusCut (s : ℝ) : ℝ :=
  smoothCut (5/4) (7/4) (2*s) - smoothCut (5/4) (7/4) s

theorem annulusCut_smooth : ContDiff ℝ ∞ annulusCut :=
  ((smoothCut_smooth (by norm_num : (5:ℝ)/4 < 7/4)).comp
    (contDiff_const.mul contDiff_id)).sub (smoothCut_smooth (by norm_num))

theorem annulusCut_nonneg (s : ℝ) : 0 ≤ annulusCut s := by
  unfold annulusCut
  rcases le_total 0 s with hs|hs
  · exact sub_nonneg.mpr (smoothCut_mono (by norm_num) (by linarith))
  rw [smoothCut_zero _ (by linarith : 2*s ≤ 5/4),
      smoothCut_zero _ (by linarith : s ≤ 5/4), sub_self]

theorem annulusCut_range (h : annulusCut s ≠ 0) : 5/8 < s ∧ s < 7/4 := by
  unfold annulusCut at h
  constructor
  · by_contra! hs
    apply h
    rw [smoothCut_zero _ (by linarith : 2*s ≤ 5/4),
        smoothCut_zero _ (by linarith : s ≤ 5/4), sub_self]
  · by_contra! hs
    apply h
    rw [smoothCut_one (by norm_num : (5:ℝ)/4 < 7/4) (by linarith : 7/4 ≤ 2*s),
        smoothCut_one (by norm_num) hs, sub_self]

theorem annulusCut_tsupport : tsupport annulusCut ⊆ Icc (5/8) (7/4) :=
  closure_minimal (fun _ h => ⟨(annulusCut_range h).1.le, (annulusCut_range h).2.le⟩)
    isClosed_Icc

theorem annulusCut_compact :
    HasCompactSupport annulusCut ∧ tsupport annulusCut ⊆ Ioo (1/2) 2 :=
  ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) annulusCut_tsupport,
    fun _ h => ⟨lt_of_lt_of_le (by norm_num) (annulusCut_tsupport h).1,
      lt_of_le_of_lt (annulusCut_tsupport h).2 (by norm_num)⟩⟩

end Strauss.High.Grid
end
