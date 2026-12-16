module

public import Strauss.High.Interpolation
public import Strauss.High.Divergence
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Order and the effect of the weight on spatial slices, Sections 4.1 and 6. -/

public section
open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Strauss.High

variable {n : ℕ} {p : ℝ}

/-- For each t, passage to a subsequence of the Lᵖ limit suffices for the order
inequalities. The null set may depend on t but not on the correction index. -/
theorem corrections_le_limit [Fact (1 ≤ ENNReal.ofReal p)]
    {u : Space n → ℝ} {w h : ℕ → Space n → ℝ}
    {v : ℕ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    {z : Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (hv : ∀ j, (v j : Space n → ℝ) =ᵐ[volume] w j)
    (hz : u =ᵐ[volume] (z : Space n → ℝ)) (hl : Tendsto v atTop (𝓝 z))
    (hw : ∀ j x, w (j + 1) x = w j x + h j x) (h₀ : ∀ j x, 0 ≤ h j x) :
    ∀ᵐ x ∂volume, ∀ j, 0 ≤ h j x ∧ h j x ≤ u x - w 0 x :=
  have ht : TendstoInMeasure volume w atTop u :=
    (tendstoInMeasure_of_tendsto_Lp hl).congr hv hz.symm
  let ⟨_, hk, ha⟩ := ht.exists_seq_tendsto_ae
  ha.mono fun x hx j =>
    have hm : Monotone (fun i => w i x) :=
      monotone_nat_of_le_succ fun i =>
        (le_add_of_nonneg_right (h₀ i x)).trans_eq (hw i x).symm
    have he : w (j + 1) x ≤ u x := ge_of_tendsto hx
      ((hk.tendsto_atTop.eventually (eventually_ge_atTop (j + 1))).mono fun _ hi => hm hi)
    ⟨h₀ j x, le_sub_iff_add_le.mpr (calc
      h j x + w 0 x ≤ h j x + w j x := add_le_add_right (hm (Nat.zero_le _)) _
      _ = w (j + 1) x := (add_comm _ _).trans (hw j x).symm
      _ ≤ u x := he)⟩

/-- On a spatial slice 0 < W ≤ 1. In particular the local lower bound for W hᵖ
is a lower bound for hᵖ itself. No inverse weight is required here. -/
theorem weighted_mass_le {W : ℝ × Space n → ℝ} (hW : Weak.IsWeight W)
    {t : ℝ} (ht : t ∈ time) (hp : 1 < p)
    {h : Space n → ℝ} (hc : Continuous h) (hk : HasCompactSupport h) (h₀ : ∀ x, 0 ≤ h x)
    (B : Set (Space n)) :
    (∫ x in B, W (t, x) * h x ^ p) ≤ ∫ x in B, h x ^ p :=
  have hp₀ := zero_lt_one.trans hp
  have hi : Integrable (fun x => h x ^ p) (volume.restrict B) :=
    ((hc.rpow_const fun _ => Or.inr hp₀.le).integrable_of_hasCompactSupport
      (hk.rpow_const hp₀.ne')).integrableOn
  integral_mono_of_nonneg
    (Eventually.of_forall fun x => mul_nonneg (hW.2 (t, x) ht).1.le (Real.rpow_nonneg (h₀ x) p))
    hi (Eventually.of_forall fun x =>
      mul_le_of_le_one_left (Real.rpow_nonneg (h₀ x) p) (hW.2 (t, x) ht).2)

/-- Sections 3.5, 4.1 and 6. Both estimates concern the same sequence, chosen
before fixing t and B. The constants at this step can depend on t and B.
The existence of such corrections is a separate part of the argument. -/
theorem exactLp_of_local_moments [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    {W E U : ℝ × Space n → ℝ} (hW : Weak.IsWeight W)
    {w h : ℕ → ℝ × Space n → ℝ}
    (hw : ∀ j t, 0 < t → ∀ x, w (j + 1) (t, x) = w j (t, x) + h j (t, x))
    (hc : ∀ t : ℝ, 0 < t → Continuous (fun x => w 0 (t, x)))
    (hk : ∀ t : ℝ, 0 < t → HasCompactSupport (fun x => w 0 (t, x)))
    (hE : ∀ t : ℝ, 0 < t → ∀ x : Space n, ‖x‖ < t → 0 < E (t, x))
    (hh : ∀ t : ℝ, 0 < t → ∀ j, Continuous (fun x => h j (t, x)) ∧
      HasCompactSupport (fun x => h j (t, x)) ∧ ∀ x, 0 ≤ h j (t, x))
    {v : ℕ → ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (hv : ∀ j, Weak.RepresentsOn p time (v j) (w j)) (hu : Weak.RepresentsOn p time u U)
    (hl : ∀ t ∈ time, Tendsto (fun j => v j t) atTop (𝓝 (u t)))
    (hb : ∀ t : ℝ, 0 < t → ∀ (y : Space n) (R : ℝ),
      (Metric.ball y R ∩ {x | 0 < E (t, x)}).Nonempty →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        (∀ᶠ j : ℕ in atTop, c * (2 : ℝ) ^ (-(j : ℝ)) ≤
          ∫ x in Metric.ball y R, W (t, x) * h j (t, x) ^ p) ∧
        (∀ᶠ j : ℕ in atTop, (∫ x in Metric.ball y R, h j (t, x)) ≤
          C * (2 : ℝ) ^ (-2 * (j : ℝ)^2))) :
    ExactLp p U :=
  have hd (t : ℝ) (ht : 0 < t) (j : ℕ) : ∀ᵐ x ∂volume,
      0 ≤ h j (t, x) ∧ h j (t, x) ≤ U (t, x) - w 0 (t, x) :=
    (corrections_le_limit (v := fun i => v i t) (w := fun i x => w i (t, x))
      (h := fun i x => h i (t, x)) (fun i => (hv i t ht.le).symm)
      (hu t ht.le) (hl t ht.le) (fun i => hw i t ht) (fun i => (hh t ht i).2.2)).mono
      fun _ hx => hx j
  exactLp_of_corrections (h := h) (w := w 0) hp hc hk hE hd fun t ht y R hB η hη =>
    let ⟨c, C, hc₀, hC, hmin, hmax⟩ := hb t ht y R hB
    high_local_of_moments (η := η) (c := c) (C := C) hp hη (fun j x => h j (t, x)) (Metric.ball y R)
      (fun j => (hh t ht j).1) (fun j => (hh t ht j).2.1)
      (fun j => (hh t ht j).2.2) hc₀ hC
      (hmin.mono fun j hj => hj.trans (weighted_mass_le hW (t := t) ht.le hp
        (hh t ht j).1 (hh t ht j).2.1 (hh t ht j).2.2 _)) hmax

/-- The conclusion is a divergent nonnegative integral on every requested ball. -/
theorem ExactLp.lintegral_eq_top {U : ℝ × Space n → ℝ}
    {u : ℝ → Lp ℝ (ENNReal.ofReal p) (volume : Measure (Space n))}
    (he : ExactLp p U) (hp : 1 < p) (hu : Weak.RepresentsOn p time u U)
    (t : ℝ) (ht : 0 < t) (y : Space n) (R : ℝ) (hR : 0 < R)
    (hB : Metric.ball y R ⊆ Metric.ball (0 : Space n) t) (η : ℝ) (hη : 0 < η) :
    (∫⁻ x in Metric.ball y R, ‖U (t, x)‖ₑ ^ (p + η)) = ∞ :=
  (not_memLp_iff_lintegral_eq_top hu (t := t) ht.le (add_pos (zero_lt_one.trans hp) hη) _).mp
    (he t ht y R hR hB η hη)

end Strauss.High
end
