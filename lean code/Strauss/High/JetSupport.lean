module

public import Strauss.High.JetWave
public import Strauss.High.ExcessSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Supports on the closed half-space. The indicator is only used after differentiation. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {t r R b p : ℝ} {x y : Space n} {z : ℝ × Space n}
variable {G : Space n → ℝ}
variable {u : ℝ × Space n → ℝ} {v w : ℝ × Space n}
open scoped NNReal
variable {L : ℝ≥0}

theorem forwardWave_support (u : ℝ × Space n → ℝ) :
    tsupport ((forwardDomain n).indicator (forwardWave u)) ⊆
      tsupport ((forwardDomain n).indicator u) := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  apply hz
  by_cases h : z ∈ forwardDomain n
  · rw [indicator_of_mem h]
    apply forwardWave_germ_zero h
    have he := notMem_tsupport_iff_eventuallyEq.mp hn
    filter_upwards [self_mem_nhdsWithin, he.filter_mono nhdsWithin_le_nhds] with y hy hye
    rwa [indicator_of_mem hy] at hye
  exact indicator_of_notMem h _

theorem jetAdjust_support (hG : ∀ y, b < ‖y‖ → G y = 0) :
    tsupport ((forwardDomain n).indicator (jetAdjust G)) ⊆
      {z : ℝ × Space n | z.1 ∈ Icc (0:ℝ) 2 ∧ ‖z.2‖ ≤ z.1 + b} := by
  refine closure_minimal ?_ ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_snd.norm (continuous_fst.add continuous_const)))
  intro z hz
  have hd : z ∈ forwardDomain n := by
    by_contra h
    exact hz (indicator_of_notMem h _)
  have ha : jetAdjust G z ≠ 0 := by simpa [Function.mem_support, hd] using hz
  refine ⟨⟨hd, ?_⟩, ?_⟩
  · exact le_of_not_gt fun h => ha (jetAdjust_outside (x := z.2) (t := z.1) hG hd (.inl h.le))
  exact le_of_not_gt fun h => ha (jetAdjust_outside (x := z.2) (t := z.1) hG hd (.inr h))

theorem jetAdjust_wave_outside (hG : ∀ y, b < ‖y‖ → G y = 0) (ht : 0 ≤ t)
    (hx : 2 < t ∨ t + b < ‖x‖) : forwardWave (jetAdjust G) (t,x) = 0 := by
  have hn : (t,x) ∉ tsupport ((forwardDomain n).indicator (forwardWave (jetAdjust G))) := by
    intro h
    obtain ⟨ht', hx'⟩ := jetAdjust_support hG (forwardWave_support _ h)
    exact hx.elim (not_lt.mpr ht'.2) (not_lt.mpr hx')
  have h := image_eq_zero_of_notMem_tsupport hn
  rwa [indicator_of_mem (show (t,x) ∈ forwardDomain n from ht)] at h

theorem jetAverage_bound (hG : ∀ y, |G y| ≤ R) (z : ℝ × Space n) :
    |jetAverage G z| ≤ R := by
  rw [jetAverage, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((jetRho_integrable n).mul_const R)
    (ae_of_all _ ?_)).trans ?_
  · intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (jetRho_nonneg y)]
    exact mul_le_mul_of_nonneg_left (hG _) (jetRho_nonneg y)
  · simp [integral_mul_const, jetRho_unit]

theorem jetAdjust_small (hG : ∀ y, |G y| ≤ R) (ht : t ≤ 1) (x : Space n) :
    |jetAdjust G (t,x)| ≤ t^2 / 2 * R := by
  simp only [jetAdjust, jetCut_one ht, mul_one, abs_mul,
    abs_of_nonneg (show 0 ≤ t^2 / 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (jetAverage_bound hG _) (by positivity)

end Strauss.High.Grid
end
