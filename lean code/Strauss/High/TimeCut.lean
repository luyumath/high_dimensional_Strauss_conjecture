module

public import Strauss.High.TimeBump
public import Strauss.High.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Time localization inside the open interval, with the closed middle interval retained. -/

@[expose] public section
noncomputable section
open Set Filter Topology
open scoped ContDiff

namespace Strauss.High.Grid

variable {t₀ L t : ℝ}

def timeArg (t₀ L t : ℝ) : ℝ := (t-t₀)/L - 1/2

def timeCut (t₀ L : ℝ) : ℝ → ℝ := timeBump ∘ timeArg t₀ L

theorem timeCut_smooth (t₀ L : ℝ) : ContDiff ℝ ∞ (timeCut t₀ L) :=
  timeBump_smooth.comp (((contDiff_id.sub contDiff_const).div_const L).sub contDiff_const)

theorem timeCut_bounds (t₀ L t : ℝ) : 0 ≤ timeCut t₀ L t ∧ timeCut t₀ L t ≤ 1 :=
  timeBump_bounds _

theorem timeCut_tsupport (hL : 0 < L) (t₀ : ℝ) :
    tsupport (timeCut t₀ L) ⊆ Icc (t₀-L/2) (t₀+3*L/2) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have hv : |timeArg t₀ L t| < 1 :=
    lt_of_not_ge (fun h => ht (timeBump_zero h))
  obtain ⟨hl,hr⟩ := abs_lt.mp hv
  unfold timeArg at hl hr
  have h₁ := (lt_div_iff₀ hL).mp (show (-1/2 : ℝ) < (t-t₀)/L by linarith)
  have h₂ := (div_lt_iff₀ hL).mp (show (t-t₀)/L < 3/2 by linarith)
  exact ⟨by linarith, by linarith⟩

theorem timeCut_central (hL : 0 < L) (ht : t ∈ Icc t₀ (t₀+L)) :
    Real.exp (-4/3) ≤ timeCut t₀ L t := by
  have h₁ : 0 ≤ (t-t₀)/L := div_nonneg (sub_nonneg.mpr ht.1) hL.le
  have h₂ : (t-t₀)/L ≤ 1 := (div_le_iff₀ hL).mpr (by linarith [ht.2])
  apply timeBump_central
  unfold timeArg
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem timeCut_grid (hL : 0 < L) (j : ℤ) :
    tsupport (timeCut (j*L) L) ⊆ outer L j ∧
    ∀ t ∈ core L j, Real.exp (-4/3) ≤ timeCut (j*L) L t := by
  constructor
  · intro t ht
    have h := timeCut_tsupport hL (j*L) ht
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro t ht
    exact timeCut_central hL ⟨ht.1, by linarith [ht.2]⟩

end Strauss.High.Grid
end
