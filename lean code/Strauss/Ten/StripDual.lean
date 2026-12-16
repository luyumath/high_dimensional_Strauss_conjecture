module

public import Strauss.Ten.StripNorm

/-! Bilinear duality against simple functions and removal of the dense-class restrictions. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]

theorem bandIntegral_unit [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤)
    (h₂ : 2 < r.toReal) (h₄ : r.toReal < 4) (s : Finset ℤ) (u : ℤ → BandSimple)
    {g : BandSimple} (hg : ‖simpleLp hq g‖ = 1) :
    ‖∫ x, bandSum hr s (simpleLp hr ∘ u) x * g.val x‖ ≤
      bandConstant * bandSize s (simpleLp hr ∘ u) := by
  have h := bandPair_unit hr hq h₂ h₄ (fun j ↦ ‖simpleLp hr (u j)‖)
    (f := bandNormalize hr ∘ u) (bandActive_unit hr s u) hg
  rwa [bandPair_integral hr hq,bandActive_sum,bandActive_size] at h

theorem bandIntegral_test [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤)
    (h₂ : 2 < r.toReal) (h₄ : r.toReal < 4) (s : Finset ℤ) (u : ℤ → BandSimple)
    (g : BandSimple) :
    ‖∫ x, bandSum hr s (simpleLp hr ∘ u) x * g.val x‖ ≤
      bandConstant * bandSize s (simpleLp hr ∘ u) * ‖simpleLp hq g‖ := by
  let y := bandSum hr s (simpleLp hr ∘ u)
  have h : (∫ x, y x * g.val x) = (‖simpleLp hq g‖ : ℂ) *
      ∫ x, y x * (bandNormalize hq g).val x := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [bandNormalize_ae hq g] with x hx
    rw [hx,mul_left_comm]
  rw [h,norm_mul,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),mul_comm]
  rcases eq_or_ne ‖simpleLp hq g‖ 0 with hg|hg
  · simp only [hg,mul_zero,le_refl]
  exact mul_le_mul_of_nonneg_right
    (bandIntegral_unit hr hq h₂ h₄ s u (bandNormalize_unit hq hg)) (norm_nonneg _)

theorem bandSimple_interior [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤)
    (h₂ : 2 < r.toReal) (h₄ : r.toReal < 4) (s : Finset ℤ) (u : ℤ → BandSimple) :
    ‖bandSum hr s (simpleLp hr ∘ u)‖ ≤ bandConstant * bandSize s (simpleLp hr ∘ u) := by
  let C := bandConstant * bandSize s (simpleLp hr ∘ u)
  have hc : 0 ≤ C := mul_nonneg bandConstant_pos.le (Real.sqrt_nonneg _)
  let y := bandSum hr s (simpleLp hr ∘ u)
  suffices he : eLpNorm y r volume ≤ ENNReal.ofReal C by
    simpa only [Lp.norm_def,ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  refine (Lp.memLp y).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top
    (q' := q) hr fun g hg ↦ ?_
  let v : BandSimple := ⟨g,(SimpleFunc.memLp_iff_finMeasSupp
    (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq).mp hg⟩
  have h := ENNReal.ofReal_le_ofReal (bandIntegral_test hr hq h₂ h₄ s u v)
  rw [ofReal_norm,ENNReal.ofReal_mul hc,simpleLp_norm,ENNReal.ofReal_toReal hg.eLpNorm_ne_top] at h
  exact h

theorem simpleLp_dense (hr : r ≠ ⊤) : DenseRange (simpleLp hr) := by
  refine Dense.mono ?_ (Lp.simpleFunc.dense (E := ℂ) (μ := volume (α := Space 10)) hr)
  intro u hu
  let f : Lp.simpleFunc ℂ r (volume (α := Space 10)) := ⟨u,hu⟩
  let g : BandSimple := ⟨Lp.simpleFunc.toSimpleFunc f,(SimpleFunc.memLp_iff_finMeasSupp
    (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr).mp (Lp.simpleFunc.memLp f)⟩
  exact ⟨g,Lp.ext ((simpleLp_ae hr g).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun f))⟩

theorem band_interior (hr : r ≠ ⊤) (h₂ : 2 < r) (h₄ : r < 4)
    (s : Finset ℤ) (f : ℤ → SpatialLp 10 r) :
    ‖bandSum hr s f‖ ≤ bandConstant * bandSize s f := by
  have hq : r.conjExponent ≠ ⊤ :=
    ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ r).mpr (ENNReal.one_lt_two.trans h₂)).ne
  apply band_bound_of_dense hr s (simpleLp_dense hr) _ f
  apply bandSimple_interior hr hq _ _ s
  · simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hr).mpr h₂
  · simpa using (ENNReal.toReal_lt_toReal hr ENNReal.ofNat_ne_top).mpr h₄

end Strauss.Ten
