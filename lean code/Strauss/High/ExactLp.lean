module

public import Strauss.Weak.Curve

/-! Pointwise-in-time meaning of (1.10), Sections 1.5 and 4.1. -/

@[expose] public section
open Set MeasureTheory
open scoped ENNReal

namespace Strauss.High

variable {n : ℕ} {p q : ℝ}

/-- The same representative has the asserted property at every positive time. -/
def ExactLp (p : ℝ) (U : ℝ × Space n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∀ (y : Space n) (R : ℝ), 0 < R →
    Metric.ball y R ⊆ Metric.ball (0 : Space n) t → ∀ η : ℝ, 0 < η →
      ¬ MemLp (fun x => U (t, x)) (ENNReal.ofReal (p + η))
        (volume.restrict (Metric.ball y R))

/-- This equivalence uses measurability of the section at the given t.
No conclusion about divergence is read off the real Bochner integral. -/
theorem not_memLp_iff_lintegral_eq_top {U : ℝ × Space n → ℝ}
    {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (h : Weak.RepresentsOn p time u U) {t : ℝ} (ht : t ∈ time)
    {s : ℝ} (hs : 0 < s) (B : Set (Space n)) :
    ¬ MemLp (fun x => U (t, x)) (ENNReal.ofReal s) (volume.restrict B) ↔
      (∫⁻ x in B, ‖U (t, x)‖ₑ ^ s) = ∞ :=
  have hm := (MemLp.ae_eq (h t ht).symm (Lp.memLp (u t))).aestronglyMeasurable.restrict (s := B)
  by rw [memLp_iff,
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.mpr hs).ne'
      ENNReal.ofReal_ne_top hm, ENNReal.toReal_ofReal hs.le, not_lt_top_iff]

/-- A bounded continuous compactly supported slice cannot coincide with a slice
satisfying (1.10). We use only the ball of radius 1/2 at time one. -/
theorem ExactLp.not_ae_eq_at_one {U : ℝ × Space n → ℝ} (h : ExactLp p U)
    {w : Space n → ℝ} (hc : Continuous w) (hk : HasCompactSupport w) :
    ¬ (fun x => U (1, x)) =ᵐ[volume] w :=
  fun he =>
    have hB := h 1 zero_lt_one 0 (1 / 2) (half_pos zero_lt_one)
      (Metric.ball_subset_ball (half_le_self zero_le_one)) 1 zero_lt_one
    hB ((MemLp.ae_eq he.symm (hc.memLp_of_hasCompactSupport hk)).mono_measure
      Measure.restrict_le_self)

end Strauss.High
end
