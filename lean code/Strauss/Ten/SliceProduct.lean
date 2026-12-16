module

public import Strauss.Ten.PowerHolder
public import Strauss.Ten.SliceEnergy

/-! The two slice estimates in the product bound for a fixed coordinate direction. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s γ : ℝ} {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]
variable (i : Fin (n+1))

theorem slice_product_integral (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hγ : 0 < γ) (hγ' : γ < 4) (hs : 0 < s) (hs' : s < 4) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : 𝓢(Space (n+1), ℂ),
      (∫⁻ w, (sliceBesov i window_smooth window_compact r₁ γ v w ^ (p-1) *
        sliceBesov i window_smooth window_compact r₀ s v w) ^ 2 ∂(sliceMeasure n)) ≤
        C * (smoothBesov γ r₁ v ^ (p-1) * smoothBesov s r₀ v) ^ 2 := by
  obtain ⟨A,_,ha⟩ := coordinate_slice i window_smooth window_compact hγ hγ' hr'.le ht'
  obtain ⟨B,_,hb⟩ := coordinate_slice i window_smooth window_compact hs hs' hr.le ht
  have hx := sub_nonneg.mpr hp.le
  refine ⟨(ENNReal.ofReal A ^ (p-1) * ENNReal.ofReal B) ^ 2,
    ENNReal.pow_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hx ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top),fun v ↦ ?_⟩
  refine (power_holder hr hr' ht ht' hp he
    (measurable_sliceBesov i window_smooth window_compact r₁ γ v)
    (measurable_sliceBesov i window_smooth window_compact r₀ s v)).trans ?_
  refine (pow_le_pow_left₀ bot_le (mul_le_mul' (ENNReal.rpow_le_rpow (ha v) hx)
    (hb v)) 2).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hx]
  ring

theorem slice_product_energy (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hγ : r₁.toReal⁻¹ < γ) (hγ' : γ < 4) (hs : 2 ≤ s) (hs' : s < 4) (hsp : s < p+1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : 𝓢(Space (n+1), ℂ), RealValued (⇑v) →
      (∫⁻ x, ‖powerValue p (v x)‖ₑ ^ 2) +
        (∫⁻ h in Ioo (0:ℝ) 1, spatialStep i s (powerValue p ∘ ⇑v) h) ≤
        C * (smoothBesov γ r₁ v ^ (p-1) * smoothBesov s r₀ v) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := local_power_energy hr.le ht ht' hγ hs hs' hp hsp 7
  obtain ⟨B,hB,hb⟩ := slice_product_integral i hr hr' ht ht' hp he
    (lt_of_le_of_lt (by positivity) hγ) hγ' (by linarith : 0 < s) hs'
  refine ⟨A*B, ENNReal.mul_ne_top hA hB,fun v hv ↦ ?_⟩
  refine (slice_power_energy_le i (zero_lt_one.trans hp) v s).trans ?_
  rw [mul_assoc A B]
  refine le_trans ?_ (mul_le_mul_right (hb v) A)
  rw [← lintegral_const_mul' _ _ hA]
  refine lintegral_mono fun w ↦ ?_
  simp only [sliceBesov_eq]
  exact ha _ (localSlice_real i hv w) _ (localSlice_support i v w)

end Strauss.Ten
