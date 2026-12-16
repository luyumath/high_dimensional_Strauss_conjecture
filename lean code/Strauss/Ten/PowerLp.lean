module

public import Strauss.Ten.PowerValue

/-! Hölder estimates for a power and its difference in L². -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p : ℝ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]

theorem power_lp_le (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    {v : Lp ℂ r₀ μ} {u : Lp ℂ r₁ μ} (hu : v =ᵐ[μ] u) :
    eLpNorm (powerValue p ∘ ⇑v) 2 μ ≤ ‖u‖ₑ ^ (p-1) * ‖v‖ₑ := by
  have hm : AEStronglyMeasurable (powerValue p ∘ ⇑v) μ :=
    (powerValue_continuous (zero_lt_one.trans hp)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable v)
  have h := power_holder (μ := μ) hr hr' ht ht' hp he
    (Lp.stronglyMeasurable u).measurable.eNorm (Lp.stronglyMeasurable v).measurable.eNorm
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable u), eLpNorm_eNorm _ (Lp.aestronglyMeasurable v)] at h
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, eLpNorm_two_sq hm,
    Lp.eNorm_def, Lp.eNorm_def]
  refine le_trans (lintegral_mono_ae ?_) h
  filter_upwards [hu] with x hx
  simp only [Function.comp_apply, powerValue_enorm hp.le, hx, le_refl]

theorem power_mem_lp (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    {v : Lp ℂ r₀ μ} {u : Lp ℂ r₁ μ} (hu : v =ᵐ[μ] u) :
    MemLp (powerValue p ∘ ⇑v) 2 μ :=
  memLp_iff.mpr ((power_lp_le hr hr' ht ht' hp he hu).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hp.le) eNorm_ne_top)
      eNorm_lt_top))

theorem power_lp_sub_le (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    {v w : Lp ℂ r₀ μ} {u z : Lp ℂ r₁ μ} (hu : v =ᵐ[μ] u) (hz : w =ᵐ[μ] z)
    {a b : Lp ℂ 2 μ} (ha : a =ᵐ[μ] powerValue p ∘ ⇑v) (hb : b =ᵐ[μ] powerValue p ∘ ⇑w) :
    ‖a-b‖ₑ ≤ ENNReal.ofReal p * ((‖u‖ₑ + ‖z‖ₑ) ^ (p-1) * ‖v-w‖ₑ) := by
  let A (x : X) := ‖u x‖ₑ + ‖z x‖ₑ
  have hm : Measurable A := (Lp.stronglyMeasurable u).measurable.eNorm.add
    (Lp.stronglyMeasurable z).measurable.eNorm
  have hA : eLpNorm A r₁ μ ≤ ‖u‖ₑ + ‖z‖ₑ := by
    have h := eLpNorm_add_le (μ := μ) (f := fun x ↦ ‖u x‖ₑ) (g := fun x ↦ ‖z x‖ₑ)
      (show 1 ≤ r₁ from Fact.out)
    rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable u),
      eLpNorm_eNorm _ (Lp.aestronglyMeasurable z)] at h
    rw [Lp.eNorm_def, Lp.eNorm_def]
    exact h
  have h := power_holder (μ := μ) hr hr' ht ht' hp he hm
    (Lp.stronglyMeasurable (v-w)).measurable.eNorm
  rw [eLpNorm_eNorm _ (Lp.aestronglyMeasurable (v-w)), ← Lp.eNorm_def] at h
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, Lp.eNorm_def (a-b),
    eLpNorm_two_sq (Lp.aestronglyMeasurable (a-b)), mul_pow]
  have h' := h.trans (ENNReal.pow_le_pow_left
    (mul_le_mul_left (ENNReal.rpow_le_rpow hA (sub_nonneg.mpr hp.le)) _))
  refine le_trans ?_ (mul_le_mul_right h' _)
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono_ae ?_
  filter_upwards [hu,hz,ha,hb,Lp.coeFn_sub a b,Lp.coeFn_sub v w] with x hux hzx hax hbx heq hd
  simp only [heq,Pi.sub_apply,hax,hbx,Function.comp_apply,A,hd,← hux,← hzx,← mul_pow]
  exact ENNReal.pow_le_pow_left (powerValue_sub_le hp.le _ _)

end Strauss.Ten
