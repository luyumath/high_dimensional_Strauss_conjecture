module

public import Strauss.Ten.PowerLine

/-! The product of the two local Besov norms on a single supported real line. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {p s γ : ℝ} {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]

/-- A bound on Hˢ itself before returning to physical differences. -/
theorem local_power_sq (hr : 2 ≤ r₀) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hγ : r₁.toReal⁻¹ < γ) (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) (H : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : 𝓢(ℝ, ℂ)), RealValued (⇑v) →
      ∀ a : ℝ, Function.support (⇑v) ⊆ Icc a (a+H) →
        ∃ g : FourierL2 ℝ, g =ᵐ[volume] powerValue p ∘ ⇑v ∧ MemHs s g ∧
          eHsSq s g ≤ C * (smoothBesov γ r₁ (lineLift v) ^ (p-1) *
            smoothBesov s r₀ (lineLift v)) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := smooth_line_top ht' hγ
  obtain ⟨B,hB,hb⟩ := smooth_line_hs hr ht (by linarith : 0 < s) hs' H
  obtain ⟨D,hD,hd⟩ := scalar_power_energy hs hs' hp hsp
  have hp' := sub_nonneg.mpr hp.le
  let K := D * (ENNReal.ofReal A ^ (p-1)) ^ 2 * B
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hD
    (ENNReal.pow_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' ENNReal.ofReal_ne_top))) hB
  refine ⟨K,hK,fun v hv a hv' ↦ ?_⟩
  obtain ⟨hm,he⟩ := hb v a hv'
  obtain ⟨g,hg,hf⟩ := hd v hv hm
  have hu : eHsSq s g ≤ K * (smoothBesov γ r₁ (lineLift v) ^ (p-1) *
      smoothBesov s r₀ (lineLift v)) ^ 2 := by
    refine hf.trans ((mul_le_mul' (mul_le_mul_right
      (pow_le_pow_left₀ bot_le (ENNReal.rpow_le_rpow (ha v) hp') 2) D) he).trans_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp']
    unfold K
    ring
  refine ⟨g,hg,(eHsSq_lt_top_iff s g).mp (hu.trans_lt ?_),hu⟩
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp' (smoothBesov_lt_top γ ht' _).ne)
      (smoothBesov_lt_top s ht _).ne)))

def lineEnergy (s : ℝ) (w : ℝ → ℂ) : ℝ≥0∞ :=
  (∫⁻ x, ‖w x‖ₑ ^ 2) + ∫⁻ h in Ioo (0:ℝ) 1,
    (∫⁻ x, ‖Rd.higherDiff 4 h w x‖ₑ ^ 2) * ENNReal.ofReal (h ^ (-1 - 2 * s))

theorem lineEnergy_eq (s : ℝ) {w : ℝ → ℂ} {g : FourierL2 ℝ} (hg : g =ᵐ[volume] w) :
    lineEnergy s w = fourthEnergy s (OrthonormalBasis.singleton Unit ℝ) g := by
  have hm := (Lp.aestronglyMeasurable g).congr hg
  rw [fourthEnergy_line_eq s hg, eLpNorm_two_sq hm, lineDifferenceSq_physical s hm, lineEnergy]

theorem local_power_energy (hr : 2 ≤ r₀) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hγ : r₁.toReal⁻¹ < γ) (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) (H : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : 𝓢(ℝ, ℂ)), RealValued (⇑v) →
      ∀ a : ℝ, Function.support (⇑v) ⊆ Icc a (a+H) →
        lineEnergy s (powerValue p ∘ ⇑v) ≤
          C * (smoothBesov γ r₁ (lineLift v) ^ (p-1) * smoothBesov s r₀ (lineLift v)) ^ 2 := by
  obtain ⟨C,hC,h⟩ := local_power_sq hr ht ht' hγ hs hs' hp hsp H
  obtain ⟨A,_,_,_,ha⟩ := fourth_compare (by linarith : 0 < s) hs'
    (OrthonormalBasis.singleton Unit ℝ)
  refine ⟨ENNReal.ofReal A * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC,fun v hv a hv' ↦ ?_⟩
  obtain ⟨g,hg,_,he⟩ := h v hv a hv'
  rw [lineEnergy_eq s hg, mul_assoc]
  exact (ha g).1.trans (mul_le_mul_right he _)

end Strauss.Ten
