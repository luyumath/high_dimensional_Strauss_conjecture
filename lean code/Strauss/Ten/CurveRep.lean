module

public import Strauss.Ten.CurveLimit

/-! The same measurable function represents the continuous curve at every time (§1.5). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
variable {v : ℝ → Lp ℝ r (volume : Measure (Space n))}
variable {F : ℕ → ℝ × Space n → ℝ} {t : ℝ} {k j : ℕ}

theorem curveLimit_error (hF : ∀ j, StronglyMeasurable (F j))
    {w : Space n → ℝ}
    (hc : ∀ i ≥ k, eLpNorm ((fun x ↦ F i (t,x)) - w) r volume ≤ ENNReal.ofReal ((1/2:ℝ)^i)) :
    eLpNorm ((fun x ↦ curveLimit F (t,x)) - w) r volume ≤
      ENNReal.ofReal (3*(1/2:ℝ)^k + (1/2:ℝ)^k) := by
  let f (j : ℕ) (x : Space n) := F j (t,x)
  let u (x : Space n) := curveLimit F (t,x)
  have hm : AEStronglyMeasurable (u - f k) volume :=
    (((curveLimit_meas hF).sub (hF k)).comp_measurable measurable_prodMk_left).aestronglyMeasurable
  have hd : eLpNorm (u - f k) r volume ≤ ENNReal.ofReal (3*(1/2:ℝ)^k) := by
    refine le_trans (eLpNorm_mono_eNorm_ae hm ?_) (curve_tail_bound (f := f) hc)
    filter_upwards [curve_summable (f := f) hc] with x hx
    rw [eNorm_eq_self]
    exact curveLimit_tail (F := F) (k := k) (z := (t,x)) hx
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  have hi := (eLpNorm_add_le (f := u - f k) (g := f k - w) (μ := volume)
    (Fact.out : 1 ≤ r)).trans (add_le_add hd (hc k le_rfl))
  rw [sub_add_sub_cancel] at hi
  exact hi

/-- In particular this applies to every finite exponent in §1.5. -/
theorem curveRep (hv : ContinuousOn v (Ici 0)) :
    ∃ U : ℝ × Space n → ℝ, Measurable U ∧
      ∀ t ≥ 0, (fun x ↦ U (t,x)) =ᵐ[volume] ⇑(v t) := by
  obtain ⟨F,hF,hc⟩ := curveSteps hv
  refine ⟨curveLimit F,(curveLimit_meas hF).measurable,fun t ht ↦ ?_⟩
  obtain ⟨k₀,hk⟩ := exists_nat_gt t
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have he : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (3*(1/2:ℝ)^k + (1/2:ℝ)^k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((hd.const_mul 3).add hd)
  have hz : eLpNorm ((fun x ↦ curveLimit F (t,x)) - ⇑(v t)) r volume = 0 := by
    refine le_bot_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds he ?_)
    filter_upwards [eventually_ge_atTop k₀] with k hk'
    exact curveLimit_error (r := r) hF (t := t) (k := k)
      (fun i hi ↦ hc i t ⟨ht,hk.le.trans (Nat.cast_le.mpr (hk'.trans hi))⟩)
  filter_upwards [(eLpNorm_eq_zero_iff (zero_lt_one.trans_le Fact.out).ne').mp hz] with x hx
  exact sub_eq_zero.mp hx

end Strauss.Ten
