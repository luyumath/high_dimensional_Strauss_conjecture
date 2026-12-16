module

public import Strauss.Weak.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Local Lᵖ on cylinders suffices for both sides of (1.3). -/

public section

open MeasureTheory Set TopologicalSpace
open scoped Distributions ContDiff

namespace Strauss

variable {n : ℕ} {p : ℝ} {U W : ℝ × Space n → ℝ}

theorem spaceTimeMeasure_eq (n : ℕ) :
    spaceTimeMeasure n = ((volume : Measure ℝ).prod (volume : Measure (Space n))).restrict
      (time ×ˢ univ) := by
  rw [spaceTimeMeasure, timeMeasure, Measure.restrict_prod_eq_prod_univ]

theorem ae_time (n : ℕ) : ∀ᵐ z ∂spaceTimeMeasure n, z.1 ∈ time :=
  (Measure.quasiMeasurePreserving_fst (μ := timeMeasure) (ν := (volume : Measure (Space n)))).ae
    (p := fun t => t ∈ time) (ae_restrict_mem measurableSet_Ici)

namespace Weak

/-- Every compact set lies in a bounded cylinder up to the negative-time null set. -/
theorem LocalPower.memLp_on_compact (h : LocalPower p U) {K : Set (ℝ × Space n)}
    (hK : IsCompact K) :
    MemLp U (ENNReal.ofReal p) ((spaceTimeMeasure n).restrict K) :=
  let ⟨R, hR, hsub⟩ := hK.isBounded.subset_closedBall_lt 0 0
  have hle : K ≤ᵐ[spaceTimeMeasure n] (Icc 0 R ×ˢ Metric.closedBall (0 : Space n) R) :=
    (ae_time n).mono fun z ht hz =>
      have hz₀ := mem_closedBall_zero_iff.mp (hsub hz)
      have htR : z.1 ≤ R := (le_abs_self z.1).trans ((norm_fst_le z).trans hz₀)
      ⟨⟨ht, htR⟩, mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans hz₀)⟩
  (h R R hR hR).mono_measure (Measure.restrict_mono_ae hle)

/-- On each compact set Hölder gives local L¹, even if the global L¹ norm is infinite. -/
theorem LocalPower.locallyIntegrable (h : LocalPower p U) (hp : 1 < p) :
    LocallyIntegrable U (spaceTimeMeasure n) :=
  letI : IsFiniteMeasureOnCompacts (spaceTimeMeasure n) :=
    inferInstanceAs (IsFiniteMeasureOnCompacts
      (((volume : Measure ℝ).restrict time).prod (volume : Measure (Space n))))
  locallyIntegrable_iff.mpr fun K hK =>
    letI : IsFiniteMeasure ((spaceTimeMeasure n).restrict K) :=
      isFiniteMeasure_restrict.mpr hK.measure_ne_top
    (h.memLp_on_compact hK).integrable (ENNReal.one_le_ofReal.mpr hp.le)

theorem LocalPower.locallyIntegrable_pow (h : LocalPower p U) (hp : 1 < p) :
    LocallyIntegrable (fun z => |U z| ^ p) (spaceTimeMeasure n) :=
  have hp₀ := zero_lt_one.trans hp
  locallyIntegrable_iff.mpr fun K hK => by
    simpa only [IntegrableOn, Real.norm_eq_abs, ENNReal.toReal_ofReal hp₀.le] using
      (h.memLp_on_compact hK).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp₀).ne'
        ENNReal.ofReal_ne_top

theorem IsWeight.aestronglyMeasurable (hW : IsWeight W) :
    AEStronglyMeasurable W (spaceTimeMeasure n) :=
  (spaceTimeMeasure_eq n).symm ▸
    hW.1.aestronglyMeasurable (measurableSet_Ici.prod MeasurableSet.univ)

theorem IsWeight.ae_norm_le_one (hW : IsWeight W) :
    ∀ᵐ z ∂spaceTimeMeasure n, ‖W z‖ ≤ 1 :=
  (ae_time n).mono fun z ht =>
    have hz := hW.2 z ht
    (Real.norm_of_nonneg hz.1.le).trans_le hz.2

/-- Both terms on the left of (1.3) are integrable for every spacetime test. -/
theorem LocalPower.integrable_residual (h : LocalPower p U) (hp : 1 < p) (hW : IsWeight W)
    (ψ : SpacetimeTest n) : Integrable (residual p W U ψ) (spaceTimeMeasure n) :=
  have hl : Integrable (fun z => U z * wave ψ z) (spaceTimeMeasure n) :=
    (h.locallyIntegrable hp).integrable_smul_right_of_hasCompactSupport
      (wave ψ).continuous (wave ψ).hasCompactSupport
  have hpow : Integrable (fun z => |U z| ^ p * ψ z) (spaceTimeMeasure n) :=
    (h.locallyIntegrable_pow hp).integrable_smul_right_of_hasCompactSupport
      ψ.continuous ψ.hasCompactSupport
  have hr : Integrable (fun z => W z * |U z| ^ p * ψ z) (spaceTimeMeasure n) := by
    simpa only [mul_assoc] using hpow.bdd_mul hW.aestronglyMeasurable hW.ae_norm_le_one
  hl.sub hr

theorem integrable_data_test (f : SpatialTest n) (ψ : SpacetimeTest n) :
    Integrable (fun x => f x * ψ (0, x)) volume :=
  have hc : Continuous (fun x : Space n => ψ (0, x)) :=
    ψ.continuous.comp (continuous_const.prodMk continuous_id)
  (f.continuous.mul hc).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mul_right (f' := fun x => ψ (0, x)))

theorem integrable_initial (f g : SpatialTest n) (ψ : SpacetimeTest n) :
    Integrable (fun x => g x * ψ (0, x) - f x * dt ψ (0, x)) volume :=
  (integrable_data_test g ψ).sub (integrable_data_test f (dt ψ))

end Weak

/-- Transfer local integrability to an a.e. equal spacetime representative. -/
theorem Weak.LocalPower.congr {V : ℝ × Space n → ℝ} (h : Weak.LocalPower p U)
    (hUV : U =ᵐ[spaceTimeMeasure n] V) : Weak.LocalPower p V :=
  fun T R hT hR => MemLp.ae_eq (ae_restrict_of_ae hUV) (h T R hT hR)

/-- The new representative must itself be measurable on the half-line. -/
theorem WeakSolution.congr {ε : ℝ} {f g : SpatialTest n} {V : ℝ × Space n → ℝ}
    (h : WeakSolution p ε f g W U) (hUV : U =ᵐ[spaceTimeMeasure n] V)
    (hm : Measurable ((time ×ˢ (univ : Set (Space n))).domRestrict V)) :
    WeakSolution p ε f g W V where
  one_lt := h.one_lt
  weight := h.weight
  measurable := hm
  localPower := h.localPower.congr hUV
  identity ψ :=
    have heq : Weak.residual p W V ψ =ᵐ[spaceTimeMeasure n] Weak.residual p W U ψ :=
      hUV.mono fun z hz => by simp only [Weak.residual, hz]
    (integral_congr_ae heq).trans (h.identity ψ)

end Strauss
end
