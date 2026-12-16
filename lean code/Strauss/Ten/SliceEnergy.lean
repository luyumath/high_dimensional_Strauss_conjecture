module

public import Strauss.Ten.Tile

/-! Measurability of the differences with all parameters, and the second Tonelli step. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {X : Type*} [MeasurableSpace X]

theorem measurable_family_higherDiff {b : X → ℝ → ℂ} (hb : Measurable (Function.uncurry b))
    {d : X → ℝ} (hd : Measurable d) (m : ℕ) :
    Measurable (fun q : X × ℝ ↦ Rd.higherDiff m (d q.1) (b q.1) q.2) := by
  simp_rw [Rd.higherDiff_def, Rd.higherDiff_apply]
  refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
  exact hb.comp (measurable_fst.prodMk (measurable_snd.add
    ((hd.comp measurable_fst).const_smul (j:ℝ))))

def lineStep (s : ℝ) (w : ℝ → ℂ) (h : ℝ) : ℝ≥0∞ :=
  (∫⁻ y, ‖Rd.higherDiff 4 h w y‖ₑ ^ 2) * ENNReal.ofReal (h ^ (-1-2*s))

theorem measurable_lineStep {b : X → ℝ → ℂ} (hb : Measurable (Function.uncurry b)) (s : ℝ) :
    Measurable (Function.uncurry (fun h : ℝ ↦ fun x : X ↦ lineStep s (b x) h)) := by
  have hb' : Measurable (Function.uncurry (fun q : ℝ × X ↦ b q.2)) :=
    hb.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm := measurable_family_higherDiff hb' (d := Prod.fst) measurable_fst 4
  exact (Measurable.lintegral_prod_right' (ν := volume)
    (hm.eNorm.pow_const 2)).mul ((measurable_fst.pow_const _).ennreal_ofReal)

variable {p : ℝ} (i : Fin (n+1))

theorem slice_power_base_le (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ)) :
    (∫⁻ x, ‖powerValue p (v x)‖ₑ ^ 2) ≤
      ∫⁻ w, ∫⁻ y, ‖localPower i p v w y‖ₑ ^ 2 ∂volume ∂(sliceMeasure n) := by
  rw [power_cells i hp v]
  exact lintegral_localized_le (b := fun w y ↦ ‖localPower i p v w y‖ₑ ^ 2)
    ((measurable_localPower i hp v).eNorm.pow_const 2)

theorem slice_power_fourth_le (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ))
    {h : ℝ} (hh : h ∈ Ioo (0:ℝ) 1) :
    (∫⁻ x, ‖Rd.higherDiff 4 (h • EuclideanSpace.single i 1) (powerValue p ∘ ⇑v) x‖ₑ ^ 2) ≤
      ∫⁻ w, ∫⁻ y, ‖Rd.higherDiff 4 h (localPower i p v w) y‖ₑ ^ 2 ∂volume ∂(sliceMeasure n) := by
  rw [fourth_cells i hp v hh]
  have hm := measurable_family_higherDiff (measurable_localPower i hp v)
    (d := fun _ ↦ h) measurable_const 4
  exact lintegral_localized_le (b := fun w y ↦ ‖Rd.higherDiff 4 h (localPower i p v w) y‖ₑ ^ 2)
    (hm.eNorm.pow_const 2)

def spatialStep (s : ℝ) (g : Space (n+1) → ℂ) (h : ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ‖Rd.higherDiff 4 (h • EuclideanSpace.single i 1) g x‖ₑ ^ 2) *
    ENNReal.ofReal (h ^ (-1-2*s))

theorem slice_power_steps_le (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ)) (s : ℝ) :
    (∫⁻ h in Ioo (0:ℝ) 1, spatialStep i s (powerValue p ∘ ⇑v) h) ≤
      ∫⁻ w, ∫⁻ h in Ioo (0:ℝ) 1, lineStep s (localPower i p v w) h ∂volume ∂(sliceMeasure n) := by
  have hm := measurable_lineStep (measurable_localPower i hp v) s
  rw [← lintegral_lintegral_swap (f := fun h w ↦ lineStep s (localPower i p v w) h)
    hm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioo (fun h hh ↦ ?_)
  unfold lineStep spatialStep
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul_left (slice_power_fourth_le i hp v hh) _

theorem slice_power_energy_le (hp : 0 < p) (v : 𝓢(Space (n+1), ℂ)) (s : ℝ) :
    (∫⁻ x, ‖powerValue p (v x)‖ₑ ^ 2) +
      (∫⁻ h in Ioo (0:ℝ) 1, spatialStep i s (powerValue p ∘ ⇑v) h) ≤
      ∫⁻ w, lineEnergy s (localPower i p v w) ∂(sliceMeasure n) := by
  have hm : Measurable fun w ↦ ∫⁻ y, ‖localPower i p v w y‖ₑ ^ 2 :=
    ((measurable_localPower i hp v).eNorm.pow_const 2).lintegral_prod_right'
  unfold lineEnergy
  rw [lintegral_add_left hm]
  exact add_le_add (slice_power_base_le i hp v) (slice_power_steps_le i hp v s)

end Strauss.Ten
