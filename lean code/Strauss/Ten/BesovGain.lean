module

public import Strauss.Ten.LpEmbed

/-! Bernstein with the exact loss of smoothness, followed by the weighted square sum in (5.10). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {σ τ : ℝ}

/-- Bernstein on one block, including the low frequency block. -/
theorem besov_bernstein_block (hpq : p ≤ q)
    (he : (n:ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) = σ-τ) :
    ∃ A : ℝ, 0 < A ∧ ∀ j : ℕ, ∀ T : 𝓢'(Space n, ℂ), ∀ f : SpatialLp n p,
      distribBlock j T = (f : 𝓢'(Space n, ℂ)) → ∃ g : SpatialLp n q,
        distribBlock j T = (g : 𝓢'(Space n, ℂ)) ∧
        ENNReal.ofReal (dyadic τ j) * ‖g‖ₑ ≤
          ENNReal.ofReal A * (ENNReal.ofReal (dyadic σ j) * ‖f‖ₑ) := by
  obtain ⟨A,hA,h⟩ := bernstein_block hpq (fun _ : Fin 0 ↦ (0 : Space n))
  refine ⟨A,hA,fun j T f hf ↦ ?_⟩
  obtain ⟨g,hg,hn⟩ := h j T f hf
  refine ⟨g,hg,?_⟩
  rw [Nat.cast_zero,zero_add,he] at hn
  have hw : dyadic τ j * ‖g‖ ≤ A * (dyadic σ j * ‖f‖) := by
    refine (mul_le_mul_of_nonneg_left hn (dyadic_pos τ j).le).trans_eq ?_
    rw [← mul_assoc, mul_left_comm (dyadic τ j) A, ← dyadic_add, add_sub_cancel, mul_assoc]
  simpa only [ENNReal.ofReal_mul (dyadic_pos _ _).le, ENNReal.ofReal_mul hA.le, ofReal_norm]
    using ENNReal.ofReal_le_ofReal hw

theorem lpBesov_bernstein (hpq : p ≤ q) (ht : p ≠ ⊤) (ht' : q ≠ ⊤)
    (he : (n:ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) = σ-τ) (hτ : 0 < τ) :
    ∃ A : ℝ, 0 < A ∧ ∀ f : SpatialLp n p, lpBesov σ ht f < ⊤ →
      ∃ g : SpatialLp n q, (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) ∧
        lpBesov τ ht' g ≤ ENNReal.ofReal A * lpBesov σ ht f := by
  obtain ⟨A,hA,h⟩ := besov_bernstein_block hpq he
  refine ⟨A,hA,fun f hf ↦ ?_⟩
  choose u hu hn using fun j ↦ h j _ _ (distribBlock_lp ht j f)
  have hsum : eFreqNorm τ (fun j ↦ ‖u j‖ₑ) ≤ ENNReal.ofReal A * lpBesov σ ht f := by
    unfold eFreqNorm lpBesov
    rw [eFreqNorm, ← ENNReal.lqNorm_const_mul]
    exact ENNReal.lqNorm_mono hn
  have hm : MemBesov τ q (f : 𝓢'(Space n, ℂ)) := by
    refine ⟨u,hu,(mem_weightedFamily_iff _ _).mpr ?_⟩
    rw [← eFreqNorm_sq_lp]
    exact ENNReal.pow_lt_top (hsum.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf))
  obtain ⟨g,hg⟩ := hm.exists_lp hτ
  refine ⟨g,hg,?_⟩
  have hblock : (fun j ↦ blockLp ht' j g) = u := by
    ext1 j
    apply Rd.eq_of_toTemperedDistribution_eq
    rw [← distribBlock_lp, ← hg, hu j]
  simpa only [lpBesov, ← hblock] using hsum

end Strauss.Ten
