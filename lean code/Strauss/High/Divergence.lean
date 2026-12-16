module

public import Strauss.High.ExactLp

/-! From the simultaneous lower bounds of Section 3.5 to (1.10), at a prescribed time. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strauss.High

variable {n : ℕ} {p : ℝ}

/-- Section 4.1, step (5). Membership would give one finite upper bound for all
corrections on the same ball. Here μ can be volume restricted to that ball. -/
theorem not_memLp_of_corrections {μ : Measure (Space n)} {s : ℝ}
    {u w : Space n → ℝ} {h : ℕ → Space n → ℝ} (hs : 0 < s)
    (hw : MemLp w (ENNReal.ofReal s) μ)
    (hd : ∀ j, ∀ᵐ x ∂μ, 0 ≤ h j x ∧ h j x ≤ u x - w x)
    (hl : Tendsto (fun j => ∫ x, (h j x) ^ s ∂μ) atTop atTop) :
    ¬ MemLp u (ENNReal.ofReal s) μ :=
  fun hu =>
    have hi : Integrable (fun x => ‖u x - w x‖ ^ s) μ := by
      simpa only [Pi.sub_apply, ENNReal.toReal_ofReal hs.le] using
        (hu.sub hw).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs).ne' ENNReal.ofReal_ne_top
    let ⟨j, hj⟩ := (hl.eventually (eventually_gt_atTop (∫ x, ‖u x - w x‖ ^ s ∂μ))).exists
    not_lt_of_ge (integral_mono_of_nonneg
      ((hd j).mono fun _ hx => Real.rpow_nonneg hx.1 _)
      hi ((hd j).mono fun _ hx =>
        Real.rpow_le_rpow hx.1 (hx.2.trans (le_abs_self _)) hs.le)) hj

/-- Fix the corrections before t, B and η. The starting error is positive throughout
the open cone. Section 6 uses the very same implication after removing the weight. -/
theorem exactLp_of_corrections {U w E : ℝ × Space n → ℝ}
    {h : ℕ → ℝ × Space n → ℝ} (hp : 1 < p)
    (hc : ∀ t : ℝ, 0 < t → Continuous (fun x => w (t, x)))
    (hk : ∀ t : ℝ, 0 < t → HasCompactSupport (fun x => w (t, x)))
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < E (t, x))
    (hd : ∀ t : ℝ, 0 < t → ∀ j, ∀ᵐ x ∂volume,
      0 ≤ h j (t, x) ∧ h j (t, x) ≤ U (t, x) - w (t, x))
    (hl : ∀ t : ℝ, 0 < t → ∀ (y : Space n) (R : ℝ),
      (Metric.ball y R ∩ {x | 0 < E (t, x)}).Nonempty → ∀ η : ℝ, 0 < η →
      Tendsto (fun j => ∫ x in Metric.ball y R, h j (t, x) ^ (p + η)) atTop atTop) :
    ExactLp p U :=
  fun t ht y R hR hB η hη =>
    have hy : y ∈ Metric.ball y R := Metric.mem_ball_self hR
    have he : 0 < E (t, y) := hE t ht y (mem_ball_zero_iff.mp (hB hy))
    not_memLp_of_corrections (u := fun x => U (t, x)) (w := fun x => w (t, x))
      (h := fun j x => h j (t, x)) (add_pos (zero_lt_one.trans hp) hη)
      (((hc t ht).memLp_of_hasCompactSupport (hk t ht)).mono_measure Measure.restrict_le_self)
      (fun j => ae_restrict_of_ae (hd t ht j)) (hl t ht y R ⟨y, hy, he⟩ η hη)

end Strauss.High
end
