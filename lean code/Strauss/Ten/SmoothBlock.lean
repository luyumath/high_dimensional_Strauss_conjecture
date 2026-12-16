module

public import Strauss.Ten.BandBlocks
public import Strauss.Ten.Integer
public import Strauss.Free.Vendor.FunctionSpaces.Rd.Sobolev.WeakDerivatives
public import Strauss.Ten.Vendor.TauCeti.MeasureTheory.Function.Lp.Norm

/-! Classical representatives for the projected derivatives in Lemma 5.A3. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


section Pointwise
variable {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem schwartz_point_le_top (u : 𝓢(V, F)) (x : V) : ‖u x‖ ≤ ‖u.toLp ⊤‖ := by
  exact Lp.norm_le_norm_top_of_ae_eq_of_continuousAt (m := (volume : Measure V))
    (f := u.toLp ⊤) (g := ⇑u) (x := x) (u.coeFn_toLp ⊤) u.continuous.continuousAt

theorem schwartz_top_le_iff (u : 𝓢(V, F)) {c : ℝ} (hc : 0 ≤ c) :
    ‖u.toLp ⊤‖ ≤ c ↔ ∀ x, ‖u x‖ ≤ c := by
  refine ⟨fun h x ↦ (schwartz_point_le_top u x).trans h, fun h ↦ Lp.norm_top_le_of_ae_bound hc ?_⟩
  filter_upwards [u.coeFn_toLp ⊤] with x hx
  exact hx.symm ▸ h x

end Pointwise

def smoothBlock (j : ℕ) : 𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (pieceSymbol j : 𝓢(Space n, ℂ))

theorem fourier_smoothBlock (j : ℕ) (u : 𝓢(Space n, ℂ)) (η : Space n) :
    𝓕 (smoothBlock j u) η = (piece j η : ℂ) * 𝓕 u η := by
  rw [smoothBlock, SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply (pieceSymbol j).hasTemperateGrowth, pieceSymbol_apply,
    smul_eq_mul]

theorem distribBlock_smooth (j : ℕ) (u : 𝓢(Space n, ℂ)) :
    distribBlock j (u : 𝓢'(Space n, ℂ)) = (smoothBlock j u : 𝓢'(Space n, ℂ)) := by
  rw [distribBlock_eq]
  exact TemperedDistribution.fourierMultiplierCLM_toTemperedDistributionCLM_eq
    (pieceSymbol j).hasTemperateGrowth u

theorem distribBlock_smooth_lp (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (j : ℕ) (u : 𝓢(Space n, ℂ)) :
    distribBlock j (u.toLp p : 𝓢'(Space n, ℂ)) =
      ((smoothBlock j u).toLp r : 𝓢'(Space n, ℂ)) := by
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq, distribBlock_smooth]

theorem smoothBlock_two (j : ℕ) (u : 𝓢(Space n, ℂ)) :
    (smoothBlock j u).toLp 2 = blockTwo j (u.toLp 2) := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_two, distribBlock_smooth_lp 2 2]

variable {k : ℕ}

theorem smoothBlock_deriv_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : 𝓢(Space n, ℂ),
      ‖(∂^{m} (smoothBlock j u)).toLp p‖ ≤ C * dyadic k j * ‖(smoothBlock j u).toLp p‖ := by
  obtain ⟨C, hC, h⟩ := bernstein_same p m
  refine ⟨C, hC, fun j u ↦ ?_⟩
  obtain ⟨g, hg, hb⟩ := h j _ _ (distribBlock_smooth_lp p p j u)
  rw [distribBlock_smooth_lp p p, Rd.iteratedLineDerivOp_toLp_eq (r := p)] at hg
  rw [Rd.eq_of_toTemperedDistribution_eq hg]
  exact hb

theorem smoothBlock_deriv_two (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : 𝓢(Space n, ℂ),
      ‖(∂^{m} (smoothBlock j u)).toLp 2‖ ≤ C * dyadic k j * ‖blockTwo j (u.toLp 2)‖ := by
  simpa only [smoothBlock_two] using smoothBlock_deriv_bound 2 m

theorem smoothBlock_deriv_point (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : 𝓢(Space n, ℂ), ‖u.toLp ⊤‖ ≤ 1 →
      ∀ x, ‖(∂^{m} (smoothBlock j u)) x‖ ≤ C * dyadic k j := by
  obtain ⟨C, hC, h⟩ := bernstein_top m
  refine ⟨C, hC, fun j u hu x ↦ (schwartz_point_le_top _ x).trans ?_⟩
  obtain ⟨g, hg, hb⟩ := h j (u.toLp ⊤)
  rw [distribBlock_smooth_lp ⊤ ⊤, Rd.iteratedLineDerivOp_toLp_eq (r := ⊤)] at hg
  rw [Rd.eq_of_toTemperedDistribution_eq hg]
  exact hb.trans (mul_le_of_le_one_right (mul_nonneg hC.le (dyadic_pos _ _).le) hu)

end Strauss.Ten
