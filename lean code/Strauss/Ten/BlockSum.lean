module

public import Strauss.Ten.StepMassDyadic

/-! Lemma 5.A6. Square integration of the fourth difference for positive-order Besov data. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {σ : ℝ} {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- Same inhomogeneous norm as for the smooth blocks, on Lᵣ representatives. -/
def lpBesov (σ : ℝ) (ht : r ≠ ⊤) (f : SpatialLp n r) : ℝ≥0∞ :=
  eFreqNorm σ (fun j ↦ ‖blockLp ht j f‖ₑ)

theorem lpBesov_sq (σ : ℝ) (ht : r ≠ ⊤) (f : SpatialLp n r) :
    lpBesov σ ht f ^ 2 = eBlockSum σ (fun j ↦ blockLp ht j f) :=
  eFreqNorm_sq_lp _ _

theorem memBesov_lp_iff_norm (σ : ℝ) (ht : r ≠ ⊤) (f : SpatialLp n r) :
    MemBesov σ r (f : 𝓢'(Space n, ℂ)) ↔ lpBesov σ ht f < ⊤ :=
  memBesov_iff_freq (fun j ↦ blockLp ht j f) (fun j ↦ distribBlock_lp ht j f)

theorem lpBesov_smooth (σ : ℝ) (ht : r ≠ ⊤) (v : 𝓢(Space n, ℂ)) :
    lpBesov σ ht (v.toLp r) = smoothBesov σ r v := by
  unfold lpBesov smoothBesov smoothLpFamily
  simp_rw [smoothBlock_lp ht]

theorem blockSum_axis (hs : 0 < σ) (hs' : σ < 4) (ht : r ≠ ⊤) (e : Space n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SpatialLp n r,
      ∫⁻ h in Ioo (0:ℝ) 1, ‖diffLp r 4 (h • e) u‖ₑ ^ 2 * ENNReal.ofReal (h ^ (-1 - 2 * σ)) ≤
        C * lpBesov σ ht u ^ 2 := by
  obtain ⟨A,hA,ha⟩ := stepShell_diffLp ht e σ
  let L := ENNReal.ofReal (Real.log 2)
  let B := ENNReal.ofReal (freqConst σ)
  refine ⟨A ^ 2 * B ^ 2 * L, ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top hA) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
    ENNReal.ofReal_ne_top, fun u ↦ ?_⟩
  let b (j : ℕ) := ENNReal.ofReal (dyadic σ j) * ‖blockLp ht j u‖ₑ
  have hi := integrate_stepShell σ (fun h ↦ ‖diffLp r 4 (h • e) u‖ₑ)
    (fun j ↦ A * freqSum σ b j) (ha u)
  refine hi.trans ?_
  simp_rw [mul_pow A, ENNReal.tsum_mul_left]
  refine (mul_le_mul_left (mul_le_mul_right (freqSum_sq_le hs hs' b) _) _).trans_eq ?_
  change A ^ 2 * (B ^ 2 * ∑' j, b j ^ 2) * L =
    A ^ 2 * B ^ 2 * L * ENNReal.lqNorm 2 b ^ 2
  rw [ENNReal.lqNorm_two_sq]
  ring

def lineDifferenceSq (σ : ℝ) (r : ℝ≥0∞) (g : ℝ → ℂ) :=
  ∫⁻ h in Ioo (0:ℝ) 1, eLpNorm (Rd.higherDiff 4 h g) r volume ^ 2 *
    ENNReal.ofReal (h ^ (-1 - 2 * σ))

theorem line_diffLp (u : SpatialLp 1 r) (h : ℝ) :
    eLpNorm (Rd.higherDiff 4 h (⇑u ∘ lineCoord.symm)) r volume =
      ‖diffLp r 4 (h • unitDir) u‖ₑ := by
  have he : lineCoord.symm h = h • unitDir := by
    rw [unitDir, ← map_smul, smul_eq_mul, mul_one]
  rw [Rd.higherDiff_def, Rd.higherDiff_comp_addHom, he, eNorm_diffLp (f := u) EventuallyEq.rfl]
  exact eLpNorm_comp_measurePreserving
    (Rd.aestronglyMeasurable_higherDiff (Lp.aestronglyMeasurable u) _ _) lineCoord.symm.measurePreserving

theorem blockSum_line (hs : 0 < σ) (hs' : σ < 4) (ht : r ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : SpatialLp 1 r,
      lineDifferenceSq σ r (⇑u ∘ lineCoord.symm) ≤ C * lpBesov σ ht u ^ 2 := by
  obtain ⟨C,hC,h⟩ := blockSum_axis hs hs' ht unitDir
  refine ⟨C,hC,fun u ↦ ?_⟩
  unfold lineDifferenceSq
  simp_rw [line_diffLp]
  exact h u

theorem blockSum {r : ℝ≥0∞} (hs : 0 < σ) (hs' : σ < 4) (hr : 2 ≤ r) (ht : r ≠ ⊤) :
    letI : Fact (1 ≤ r) := ⟨one_le_two.trans hr⟩
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓢'(Space 1, ℂ), MemBesov σ r u →
      ∃ f : SpatialLp 1 r, u = (f : 𝓢'(Space 1, ℂ)) ∧ lpBesov σ ht f < ⊤ ∧
        lineDifferenceSq σ r (⇑f ∘ lineCoord.symm) ≤ ENNReal.ofReal C * lpBesov σ ht f ^ 2 := by
  let _ : Fact (1 ≤ r) := ⟨one_le_two.trans hr⟩
  obtain ⟨C,hC,h⟩ := blockSum_line hs hs' ht
  refine ⟨C.toReal + 1, by positivity, fun u hu ↦ ?_⟩
  obtain ⟨f,rfl⟩ := hu.exists_lp hs
  refine ⟨f,rfl,(memBesov_lp_iff_norm σ ht f).mp hu,(h f).trans (mul_le_mul_left ?_ _)⟩
  exact (ENNReal.ofReal_toReal hC).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

end Strauss.Ten
