module

public import Strauss.High.ExactLp
public import Strauss.High.Parameters

/-! Applying the parameter construction to solutions at one common positive time. -/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Strauss.High

variable {n : ℕ} {p q : ℝ}

/-- A single time slice lies in L¹ by finite propagation and Hölder. -/
theorem integrable_slice {u : Weak.SolutionCurve n p q} {R₀ : ℝ}
    (hp : 1 < p) (hs : u.Supported R₀) {t : ℝ} (ht : t ∈ time) :
    Integrable (u.inLp t) volume :=
  let B := Metric.closedBall (0 : Space n) (t + R₀)
  have hk : IsCompact B := isCompact_closedBall _ _
  letI : IsFiniteMeasure ((volume : Measure (Space n)).restrict B) :=
    isFiniteMeasure_restrict.mpr hk.measure_ne_top
  have hi : IntegrableOn (u.inLp t) B volume :=
    ((Lp.memLp (u.inLp t)).mono_measure Measure.restrict_le_self).integrable
      (ENNReal.one_le_ofReal.mpr hp.le)
  have he : B.indicator (u.inLp t : Space n → ℝ) =ᵐ[volume] (u.inLp t : Space n → ℝ) :=
    (hs t ht).mono fun x hx => by
      by_cases h : x ∈ B
      · exact indicator_of_mem h _
      · have h' : x ∈ {y : Space n | t + R₀ < ‖y‖} :=
          lt_of_not_ge (fun hy => h (mem_closedBall_zero_iff.mpr hy))
        rw [indicator_of_notMem h]
        exact (show u.inLp t x = 0 from (indicator_of_mem h' _).symm.trans hx).symm
  ((integrable_indicator_iff hk.measurableSet).mpr hi).congr he

/-- L¹ distance at time t. The finiteness needed below follows from integrable_slice. -/
def sliceDistance (t : ℝ) (w : Space n → ℝ) (u : Weak.SolutionCurve n p q) : ℝ :=
  ∫ x, ‖u.inLp t x - w x‖

/-- In Section 4.1 at t = 1, (1.10) rules out distance zero from the supersolution. -/
theorem sliceDistance_pos {u : Weak.SolutionCurve n p q} {R₀ : ℝ} {w : Space n → ℝ}
    (hp : 1 < p) (hs : u.Supported R₀) (hc : Continuous w) (hk : HasCompactSupport w)
    (hu : Weak.RepresentsOn p time u.inLp u.value) (hex : ExactLp p u.value) :
    0 < sliceDistance 1 w u :=
  have h₁ : (1 : ℝ) ∈ time := zero_le_one
  have hi : Integrable (fun x => ‖u.inLp 1 x - w x‖) volume :=
    ((integrable_slice hp hs h₁).sub (hc.integrable_of_hasCompactSupport hk)).norm
  have hn : 0 ≤ (fun x => ‖u.inLp 1 x - w x‖) := fun _ => norm_nonneg _
  lt_of_le_of_ne (integral_nonneg hn) fun hzero =>
    have he := (integral_eq_zero_iff_of_nonneg hn hi).mp hzero.symm
    have heq : (u.inLp 1 : Space n → ℝ) =ᵐ[volume] w :=
      he.mono fun _ hx => sub_eq_zero.mp (norm_eq_zero.mp hx)
    hex.not_ae_eq_at_one hc hk ((hu 1 h₁).trans heq)

/-- Section 4.1, separation lemma. The selected parameters work for every pair at the
same prescribed positive time. No uniqueness or injectivity of the family is assumed. -/
theorem separate [Fact (1 ≤ ENNReal.ofReal p)] (u : Ioc (0 : ℝ) 1 → Weak.SolutionCurve n p q) (t : Ioi (0 : ℝ))
    (w : Space n → ℝ) {A : ℝ} (hA : 0 < A)
    (h : ∀ s, 0 < sliceDistance t w (u s) ∧ sliceDistance t w (u s) ≤ A * (s : ℝ) ^ 2) :
    ∃ σ : ℕ → Ioc (0 : ℝ) 1, (σ 0 : ℝ) = 1 ∧
      ∀ i j, i ≠ j → 0 < ‖(u (σ i)).inLp t - (u (σ j)).inLp t‖ :=
  let d := fun s => sliceDistance t w (u s)
  have hd : ∀ s, 0 < d s := fun s => (h s).1
  have hb : ∀ s, d s ≤ A * (s : ℝ) ^ 2 := fun s => (h s).2
  let σ := parameters hA hd
  have hm := strictAnti_distance hA hd hb
  ⟨σ, parameters_zero hA hd, fun i j hij =>
    norm_pos_iff.mpr (sub_ne_zero.mpr fun he =>
      hij (hm.injective (show d (σ i) = d (σ j) from
        congrArg (fun f : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n)) =>
          ∫ x, ‖f x - w x‖) he)))⟩

/-- Apply the separation lemma to the same family as (1.10), using the estimate
in Section 4.1 at T = 1. Both the time-slice and spacetime conclusions are retained. -/
theorem separate_at_one [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)]
    (hp : 1 < p) (u : Ioc (0 : ℝ) 1 → Weak.SolutionCurve n p q)
    {w : Space n → ℝ} (hc : Continuous w) (hk : HasCompactSupport w)
    {R₀ A : ℝ} (hA : 0 < A)
    (hr : ∀ s, (u s).Regular) (hs : ∀ s, (u s).Supported R₀)
    (hex : ∀ s, ExactLp p (u s).value)
    (hb : ∀ s, sliceDistance 1 w (u s) ≤ A * (s : ℝ) ^ 2) :
    ∃ σ : ℕ → Ioc (0 : ℝ) 1, (σ 0 : ℝ) = 1 ∧
      ∀ i j, i ≠ j →
        0 < ‖(u (σ i)).inLp 1 - (u (σ j)).inLp 1‖ ∧
        ¬ (u (σ i)).value =ᵐ[spaceTimeMeasure n] (u (σ j)).value :=
  let ⟨σ, hzero, hd⟩ := separate u ⟨1, zero_lt_one⟩ w hA fun s =>
    ⟨sliceDistance_pos hp (hs s) hc hk (hr s).repP (hex s), hb s⟩
  ⟨σ, hzero, fun i j hij =>
    ⟨hd i j hij, (hr _).not_ae_eq (hr _) hp ⟨1, zero_lt_one, hd i j hij⟩⟩⟩

end Strauss.High
end
