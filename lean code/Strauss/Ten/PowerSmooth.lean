module

public import Strauss.Ten.SliceProduct
public import Strauss.Ten.SmoothDecay

/-! Summing the directional estimates in §5.1 and applying the fourth-difference characterization. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p s γ : ℝ} {r₀ r₁ : ℝ≥0∞} [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)]

def spaceEnergy (s : ℝ) (g : Space (n+1) → ℂ) : ℝ≥0∞ :=
  (∫⁻ x, ‖g x‖ₑ ^ 2) +
    ∑ i : Fin (n+1), ∫⁻ h in Ioo (0:ℝ) 1, spatialStep i s g h

theorem spaceEnergy_eq (s : ℝ) {g : Space (n+1) → ℂ} {f : FourierL2 (Space (n+1))}
    (hf : f =ᵐ[volume] g) :
    spaceEnergy s g = fourthEnergy s (EuclideanSpace.basisFun (Fin (n+1)) ℝ) f := by
  have hm := (Lp.aestronglyMeasurable f).congr hf
  rw [fourthEnergy_space s hf, Lp.eNorm_def, eLpNorm_congr_ae hf, eLpNorm_two_sq hm]
  rfl

theorem spaceEnergy_memLp {g : Space (n+1) → ℂ} (hg : AEStronglyMeasurable g volume)
    (he : spaceEnergy s g < ⊤) : MemLp g 2 volume := by
  have h : eLpNorm g 2 volume ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq hg]
    exact lt_of_le_of_lt le_self_add he
  exact memLp_iff.mpr ((ENNReal.pow_lt_top_iff.mp h).resolve_right two_ne_zero)

theorem power_smooth_energy (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hγ : r₁.toReal⁻¹ < γ) (hγ' : γ < 4) (hs : 2 ≤ s) (hs' : s < 4) (hsp : s < p+1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : 𝓢(Space (n+1), ℂ), RealValued (⇑v) →
      spaceEnergy s (powerValue p ∘ ⇑v) ≤
        C * (smoothBesov γ r₁ v ^ (p-1) * smoothBesov s r₀ v) ^ 2 := by
  choose A hA ha using fun i : Fin (n+1) ↦
    slice_product_energy i hr hr' ht ht' hp he hγ hγ' hs hs' hsp
  refine ⟨∑ i, A i, ENNReal.sum_ne_top.mpr (fun i _ ↦ hA i),fun v hv ↦ ?_⟩
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ ha i v hv)
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ le_rfl
  exact Finset.single_le_sum (f := fun _ : Fin (n+1) ↦ ∫⁻ x, ‖powerValue p (v x)‖ₑ ^ 2)
    (fun _ _ ↦ bot_le) (Finset.mem_univ 0)

/-- The real-valued Schwartz case. The L² representative is obtained from the zeroth term. -/
theorem power_smooth (hr : 2 < r₀) (hr' : 2 < r₁) (ht : r₀ ≠ ⊤) (ht' : r₁ ≠ ⊤)
    (hp : 1 < p) (he : (p-1) / r₁.toReal + 1 / r₀.toReal = 1/2)
    (hγ : r₁.toReal⁻¹ < γ) (hγ' : γ < 4) (hs : 2 ≤ s) (hs' : s < 4) (hsp : s < p+1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ v : 𝓢(Space (n+1), ℂ), RealValued (⇑v) →
      ∃ hm : MemLp (powerValue p ∘ ⇑v) 2 volume, MemHs s (hm.toLp _) ∧
        eHsSq s (hm.toLp _) ≤ C * (smoothBesov γ r₁ v ^ (p-1) * smoothBesov s r₀ v) ^ 2 := by
  obtain ⟨A,hA,ha⟩ := power_smooth_energy (n := n) hr hr' ht ht' hp he hγ hγ' hs hs' hsp
  obtain ⟨_,B,_,_,hb⟩ := fourth_compare (by linarith : 0 < s) hs'
    (EuclideanSpace.basisFun (Fin (n+1)) ℝ)
  refine ⟨ENNReal.ofReal B * A, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA,fun v hv ↦ ?_⟩
  have hf : spaceEnergy s (powerValue p ∘ ⇑v) < ⊤ :=
    lt_of_le_of_lt (ha v hv) (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hA)
      (ENNReal.pow_lt_top (ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp.le)
          (smoothBesov_lt_top γ ht' v).ne)) (smoothBesov_lt_top s ht v))))
  have hm := spaceEnergy_memLp
    ((powerValue_continuous (zero_lt_one.trans hp)).comp v.continuous).aestronglyMeasurable hf
  have heq := spaceEnergy_eq s hm.coeFn_toLp
  refine ⟨hm,(memHs_iff_fourth (by linarith : 0 < s) hs' _ _).mpr (heq ▸ hf),?_⟩
  rw [mul_assoc]
  exact (hb _).2.trans (mul_le_mul_right (heq.symm.trans_le (ha v hv)) _)

end Strauss.Ten
