module

public import Strauss.Ten.BandSum
public import Mathlib.Order.Filter.AtTopBot.Interval

/-! The symmetric integer exhaustion and vanishing tails in the time-space norm in 5.A9. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal


namespace Strauss.Ten
open Strauss.Free



def bandWindow (l : ℕ) : Finset ℤ := Finset.Icc (-(l : ℤ)) l

theorem bandWindow_mono {l m : ℕ} (hlm : l ≤ m) : bandWindow l ⊆ bandWindow m :=
  Finset.Icc_subset_Icc (by omega) (by omega)

theorem bandWindow_tendsto : Tendsto bandWindow atTop atTop := Finset.tendsto_Icc_neg

def annularPartial (h k : L2 10) (l : ℕ) (t : ℝ) : L2 10 :=
  ∑ j ∈ bandWindow l, annularWave h k j t

theorem annularPartial_continuous (h k : L2 10) (l : ℕ) :
    Continuous (annularPartial h k l) :=
  continuous_finsetSum _ fun j _ ↦ annularWave_continuous h k j

def bandTail (h k : L2 10) (l : ℕ) : ℝ≥0∞ :=
  ∑' j : {j // j ∉ bandWindow l}, bandEnergy h k j

theorem bandTail_zero {h : L2 10} (hh : MemHs 1 h) (k : L2 10) :
    Tendsto (bandTail h k) atTop (𝓝 0) :=
  (ENNReal.tendsto_tsum_compl_atTop_zero (bandEnergy_finite hh k)).comp bandWindow_tendsto

theorem bandTail_le (h k : L2 10) (l m : ℕ) :
    ∑ j ∈ bandWindow m \ bandWindow l, bandEnergy h k j ≤ bandTail h k l := by
  refine le_trans ?_ (tsum_subtype {j | j ∉ bandWindow l} (bandEnergy h k)).symm.le
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (sum_le_tsum _)
  exact fun j hj ↦ (Set.indicator_of_mem (Finset.mem_sdiff.mp hj).2 _).symm

theorem eRoot_bound {x b : ℝ≥0∞} (h : x ^ 2 ≤ b) : x ≤ b ^ (2 : ℝ)⁻¹ := by
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero,
    ← ENNReal.rpow_two (b ^ (2 : ℝ)⁻¹),ENNReal.rpow_inv_rpow two_ne_zero]
  exact h

variable (p : ℝ) (h₂ : 2 ≤ p) (h₃ : p ≤ 3)

def mixedTail (h k : L2 10) (l : ℕ) : ℝ≥0∞ :=
  (bandPrice p h₂ h₃ * bandTail h k l) ^ (2 : ℝ)⁻¹

theorem mixedTail_zero {h : L2 10} (hh : MemHs 1 h) (k : L2 10) :
    Tendsto (mixedTail p h₂ h₃ h k) atTop (𝓝 0) := by
  have he := ENNReal.Tendsto.const_mul (bandTail_zero hh k) (Or.inr (bandPrice_ne_top p h₂ h₃))
  unfold mixedTail
  simpa only [Function.comp_def,mul_zero,ENNReal.zero_rpow_of_pos (by positivity : 0 < (2:ℝ)⁻¹)]
    using (ENNReal.continuous_rpow_const (y := (2 : ℝ)⁻¹) |>.tendsto _).comp he

theorem annularPartial_tail (h k : L2 10) {l m : ℕ} (hlm : l ≤ m)
    {μ : Measure ℝ} (hμ : μ ≤ volume) :
    waveMixed (fun t ↦ annularPartial h k m t - annularPartial h k l t)
      (ENNReal.ofReal p) (eRho0 p h₂ h₃) μ ≤ mixedTail p h₂ h₃ h k l := by
  simp only [annularPartial,← Finset.sum_sdiff_eq_sub (bandWindow_mono hlm)]
  apply eRoot_bound
  exact (annularWave_sum_sq p h₂ h₃ h k _ hμ).trans (mul_le_mul_right (bandTail_le h k l m) _)

theorem annularPartial_cauchy {h : L2 10} (hh : MemHs 1 h) (k : L2 10)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∀ m, l ≤ m →
      waveMixed (fun t ↦ annularPartial h k m t - annularPartial h k l t)
        (ENNReal.ofReal p) (eRho0 p h₂ h₃) volume < ε := by
  filter_upwards [(mixedTail_zero p h₂ h₃ hh k).eventually (gt_mem_nhds hε)] with l hl m hm
  exact (annularPartial_tail p h₂ h₃ h k hm le_rfl).trans_lt hl

end Strauss.Ten
