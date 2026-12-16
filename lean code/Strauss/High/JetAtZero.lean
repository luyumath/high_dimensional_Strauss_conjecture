module

public import Strauss.High.JetPositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One-sided difference quotients on the closed half-space. -/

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

variable {F B : Space n → ℝ}

/-- The remainder is measured with the spatial argument varying as well. -/
theorem jet_hasFDeriv_initial
    (h₀ : ∀ x, u (0,x) = 0) (hF : Continuous F) (hB : Continuous B)
    (he : ∀ z : ℝ × Space n, 0 < z.1 → z.1 < 1 →
      |u z - z.1 * F z.2| ≤ z.1 * (z.1 * B z.2)) (x : Space n) :
    HasFDerivWithinAt u (F x • ContinuousLinearMap.fst ℝ ℝ (Space n))
      (forwardDomain n) (0,x) := by
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hc₁ : Continuous (fun z : ℝ × Space n => z.1 * B z.2 + |F z.2 - F x|) := by fun_prop
  have hc₂ : ∀ᶠ z : ℝ × Space n in 𝓝 (0,x), z.1 * B z.2 + |F z.2 - F x| < c :=
    hc₁.continuousAt.eventually_lt continuousAt_const (by simpa using hc)
  have ht : ∀ᶠ z : ℝ × Space n in 𝓝 (0,x), z.1 < 1 :=
    continuous_fst.continuousAt.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hc₂.filter_mono nhdsWithin_le_nhds,
    ht.filter_mono nhdsWithin_le_nhds] with z hz hzc hzt
  change 0 ≤ z.1 at hz
  simp only [h₀, sub_zero, smul_apply, ContinuousLinearMap.coe_fst', Prod.fst_sub,
    smul_eq_mul, Real.norm_eq_abs]
  rcases hz.eq_or_lt with h | h
  · obtain ⟨t,y⟩ := z
    change 0 = t at h
    subst t
    simp only [h₀, mul_zero, sub_zero, abs_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  have hn : z.1 ≤ ‖z - (0,x)‖ := by
    have hm := norm_fst_le (z - (0,x))
    change ‖z.1 - (0:ℝ)‖ ≤ _ at hm
    rwa [sub_zero, Real.norm_eq_abs, abs_of_pos h] at hm
  calc
    |u z - F x * z.1| = |(u z - z.1 * F z.2) + z.1 * (F z.2 - F x)| := by
      congr 1
      ring
    _ ≤ |u z - z.1 * F z.2| + |z.1 * (F z.2 - F x)| := abs_add_le _ _
    _ ≤ z.1 * (z.1 * B z.2) + z.1 * |F z.2 - F x| :=
      add_le_add (he z h hzt) (by rw [abs_mul, abs_of_pos h])
    _ ≤ z.1 * c := by rw [← mul_add]; exact mul_le_mul_of_nonneg_left hzc.le hz
    _ ≤ c * ‖z - (0,x)‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hn hc.le

theorem jet_eval_initial (h : HasFDerivWithinAt u
    (r • ContinuousLinearMap.fst ℝ ℝ (Space n)) (forwardDomain n) (0,x))
    (v : ℝ × Space n) : forwardD v u (0,x) = r * v.1 := by
  rw [forwardD, h.fderivWithin (forward_unique n _ (show (0:ℝ) ≤ 0 from le_rfl))]
  rfl

theorem jet_continuous_initial (h₀ : ∀ x, u (0,x) = F x) (hF : Continuous F)
    (C : ℝ) (he : ∀ z : ℝ × Space n, 0 < z.1 → z.1 < 1 →
      |u z - F z.2| ≤ z.1 * C) (x : Space n) :
    ContinuousWithinAt u (forwardDomain n) (0,x) := by
  have hl : Tendsto (fun z : ℝ × Space n => z.1 * C) (𝓝[forwardDomain n] (0,x)) (𝓝 0) := by
    have hc : Continuous (fun z : ℝ × Space n => z.1 * C) := by fun_prop
    simpa using (hc.continuousWithinAt (x := ((0:ℝ),x)) (s := forwardDomain n)).tendsto
  have hs : Tendsto (fun z => u z - F z.2) (𝓝[forwardDomain n] (0,x)) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hl
    have ht : ∀ᶠ z : ℝ × Space n in 𝓝 (0,x), z.1 < 1 :=
      continuous_fst.continuousAt.eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, ht.filter_mono nhdsWithin_le_nhds] with z hz ht'
    rcases (show 0 ≤ z.1 from hz).eq_or_lt with h | h
    · obtain ⟨t,y⟩ := z
      change 0 = t at h
      subst t
      simp [h₀]
    exact he z h ht'
  have hf : Tendsto (fun z : ℝ × Space n => F z.2) (𝓝[forwardDomain n] (0,x)) (𝓝 (F x)) :=
    (hF.comp continuous_snd).continuousWithinAt.tendsto
  simpa [ContinuousWithinAt, h₀] using hs.add hf

end Strauss.High.Grid
end
