module

public import Strauss.Ten.ReverseLine

/-! Line blocks, with fourth derivatives extracted on every high frequency annulus. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Distribution Metric
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem reverse_block_lp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ)
      (u : 𝓢'(Space 1, ℂ)) (f g : SpatialLp 1 p),
      distribBlock (j+1) u = (f : 𝓢'(Space 1, ℂ)) →
      ∂^{fun _ : Fin k ↦ unitDir} (f : 𝓢'(Space 1, ℂ)) = (g : 𝓢'(Space 1, ℂ)) →
      ‖f‖ ≤ C ^ k * dyadic (-(k : ℝ)) (j + 1) * ‖g‖ := by
  obtain ⟨C,hC,h⟩ := reverse_lp_line
  refine ⟨C * (4 * Real.pi), by positivity, ?_⟩
  intro p hp j k u f g hf hg
  have ha := annulus_succ j u
  rw [hf] at ha
  rw [← innerRadius_ratio]
  exact h k (innerRadius_pos j) f g ha hg

theorem reverse_line_block :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)], r ≠ ⊤ →
      ∀ (j k : ℕ) (g : 𝓢(Space 1, ℂ)),
        ‖(smoothBlock (j + 1) g).toLp r‖ ≤
          (C ^ k * kernelBound 1) * dyadic (-(k : ℝ)) (j+1) *
            ‖(∂^{fun _ : Fin k ↦ unitDir} g).toLp r‖ := by
  obtain ⟨C,hC,h⟩ := reverse_block_lp
  refine ⟨C,hC,?_⟩
  intro p hp ht j k g
  let m : Fin k → Space 1 := fun _ ↦ unitDir
  have hf := distribBlock_smooth_lp p p (j+1) g
  have hd := Rd.iteratedLineDerivOp_toLp_eq (p := p) (r := p) (smoothBlock (j+1) g) m
  have hn := h (p := p) j k _ _ _ hf hd
  rw [smoothBlock_deriv_comm] at hn
  refine hn.trans ((mul_le_mul_of_nonneg_left (norm_smoothBlock_le ht (j+1) (∂^{m} g))
    (mul_nonneg (pow_nonneg hC k) (dyadic_pos _ _).le)).trans_eq ?_)
  simp only [m, mul_assoc, mul_left_comm, mul_comm]

theorem eLpNorm_lineLift (r : ℝ≥0∞) (g : 𝓢(ℝ, ℂ)) :
    eLpNorm (lineLift g) r volume = eLpNorm g r volume :=
  eLpNorm_comp_measurePreserving g.continuous.aestronglyMeasurable lineCoord.measurePreserving

theorem eLpNorm_lineLift_deriv (r : ℝ≥0∞) (g : 𝓢(ℝ, ℂ)) (k : ℕ) :
    eLpNorm (∂^{fun _ : Fin k ↦ unitDir} (lineLift g) : 𝓢(Space 1, ℂ)) r volume =
      eLpNorm (iteratedDeriv k (⇑g)) r volume := by
  rw [lineLift_iterated, eLpNorm_lineLift]
  exact congrArg (fun f : ℝ → ℂ ↦ eLpNorm f r volume)
    (funext (iterated_line_apply k g))

def lineBlockNorm (r : ℝ≥0∞) [Fact (1 ≤ r)] (j : ℕ) (g : 𝓢(ℝ, ℂ)) : ℝ≥0∞ :=
  ‖(smoothBlock j (lineLift g)).toLp r‖ₑ

theorem lineBlockNorm_le (ht : r ≠ ⊤) (j : ℕ) (g : 𝓢(ℝ, ℂ)) :
    lineBlockNorm r j g ≤ ENNReal.ofReal (kernelBound 1) * eLpNorm g r volume := by
  have he := ENNReal.ofReal_le_ofReal (norm_smoothBlock_le ht j (lineLift g))
  rw [ENNReal.ofReal_mul (kernelBound_nonneg _), ofReal_norm, ofReal_norm,
    ← eLpNorm_schwartz r (lineLift g), eLpNorm_lineLift] at he
  exact he

theorem lineBlockNorm_high :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {r : ℝ≥0∞} [Fact (1 ≤ r)], r ≠ ⊤ →
      ∀ (j : ℕ), 0 < j → ∀ g : 𝓢(ℝ, ℂ),
        lineBlockNorm r j g ≤ C * ENNReal.ofReal (dyadic (-4) j) *
          eLpNorm (iteratedDeriv 4 (⇑g)) r volume := by
  obtain ⟨C,hC,h⟩ := reverse_line_block
  refine ⟨ENNReal.ofReal (C ^ 4 * kernelBound 1), ENNReal.ofReal_ne_top, ?_⟩
  intro p hp ht j hj g
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have he := ENNReal.ofReal_le_ofReal (h ht j 4 (lineLift g))
  have h0 := mul_nonneg (pow_nonneg hC 4) (kernelBound_nonneg 1)
  rw [ENNReal.ofReal_mul (mul_nonneg h0 (dyadic_pos _ _).le), ENNReal.ofReal_mul h0,
    ofReal_norm, ofReal_norm, ← eLpNorm_schwartz p (∂^{fun _ : Fin 4 ↦ unitDir} (lineLift g)), eLpNorm_lineLift_deriv] at he
  simpa only [lineBlockNorm, Nat.cast_ofNat, Nat.succ_eq_add_one] using he

end Strauss.Ten
