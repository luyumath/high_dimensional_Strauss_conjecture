module

public import Strauss.Ten.DiffLp

/-! The two bounds on every block in Lemma 5.A6, including arbitrary Lᵣ inputs. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem extend_block_estimate (ht : r ≠ ⊤) (D T : SpatialLp n r →L[ℂ] SpatialLp n r)
    {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (h : ∀ G : 𝓢(Space n, ℂ), ‖D (T (G.toLp r))‖ₑ ≤ A * ‖T (G.toLp r)‖ₑ)
    (u : SpatialLp n r) : ‖D (T u)‖ₑ ≤ A * ‖T u‖ₑ := by
  refine DenseRange.induction_on (p := fun f : SpatialLp n r ↦ ‖D (T f)‖ₑ ≤ A * ‖T f‖ₑ)
    (SchwartzMap.denseRange_toLpCLM (F := ℂ) ht) u ?_ (fun G ↦ h G)
  exact isClosed_le (D.continuous.comp T.continuous).eNorm
    ((ENNReal.continuous_const_mul hA).comp T.continuous.eNorm)

theorem diffLp_block_sharp (ht : r ≠ ⊤) (e : Space n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (h : ℝ) (u : SpatialLp n r),
      ‖diffLp r 4 (h • e) (blockLp ht j u)‖ₑ ≤
        ‖h‖ₑ ^ 4 * (C * ENNReal.ofReal (dyadic 4 j)) * ‖blockLp ht j u‖ₑ := by
  let m := fun _ : Fin 4 ↦ e
  obtain ⟨C,hC,hb⟩ := smoothBlock_deriv_bound r m
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, fun j h u ↦ ?_⟩
  refine extend_block_estimate ht _ _ (ENNReal.mul_ne_top (ENNReal.pow_ne_top eNorm_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) ?_ u
  intro G
  rw [← smoothBlock_lp ht, mul_assoc]
  refine (eNorm_diffLp_smooth ht h e 4 (smoothBlock j G)).trans (mul_le_mul_right ?_ _)
  have he := ENNReal.ofReal_le_ofReal (hb j G)
  rw [ENNReal.ofReal_mul (mul_pos hC (dyadic_pos _ _)).le, ENNReal.ofReal_mul hC.le,
    ofReal_norm, ofReal_norm, Nat.cast_ofNat] at he
  exact he

theorem diffLp_block_min (ht : r ≠ ⊤) (e : Space n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (j : ℕ) (h : ℝ) (u : SpatialLp n r),
      ‖diffLp r 4 (h • e) (blockLp ht j u)‖ₑ ≤
        min (16 * ‖blockLp ht j u‖ₑ)
          (‖h‖ₑ ^ 4 * (C * ENNReal.ofReal (dyadic 4 j)) * ‖blockLp ht j u‖ₑ) := by
  obtain ⟨C,hC,hb⟩ := diffLp_block_sharp ht e
  refine ⟨C,hC,fun j h u ↦ le_min ?_ (hb j h u)⟩
  simpa only [show (2 : ℝ≥0∞) ^ 4 = 16 by norm_num] using
    eNorm_diffLp_crude 4 (h • e) (blockLp ht j u)

end Strauss.Ten
