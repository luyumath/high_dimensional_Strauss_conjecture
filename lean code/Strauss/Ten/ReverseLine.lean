module

public import Strauss.Ten.SliceBounds
public import Strauss.Ten.SmoothSum
public import Strauss.Ten.Vendor.TauCompat.Analysis.Distribution.TemperedDistribution.Bernstein

/-! The annulus in Fourier variables and the derivative factor for the high line blocks. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Distribution Metric
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem smoothBlock_lp (ht : r ≠ ⊤) (j : ℕ) (g : 𝓢(Space n, ℂ)) :
    (smoothBlock j g).toLp r = blockLp ht j (g.toLp r) := by
  apply Rd.eq_of_toTemperedDistribution_eq
  rw [← distribBlock_lp, distribBlock_smooth_lp r r]

theorem norm_smoothBlock_le (ht : r ≠ ⊤) (j : ℕ) (g : 𝓢(Space n, ℂ)) :
    ‖(smoothBlock j g).toLp r‖ ≤ kernelBound n * ‖g.toLp r‖ := by
  rw [smoothBlock_lp ht]
  exact norm_blockLp_le ht _ _

theorem smoothBlock_deriv_comm {k : ℕ} (m : Fin k → Space n) (j : ℕ) (g : 𝓢(Space n, ℂ)) :
    ∂^{m} (smoothBlock j g) = smoothBlock j (∂^{m} g) := by
  have he : 𝓕 (∂^{m} (smoothBlock j g)) = 𝓕 (smoothBlock j (∂^{m} g)) := by
    ext η
    rw [fourier_smoothBlock_deriv, fourier_smoothBlock]
  simpa only [fourierInv_fourier_eq] using congrArg
    (fun u : 𝓢(Space n, ℂ) ↦ 𝓕⁻ u) he

/-- Inner radius in cycles, so that the angular inner radius is exactly 2ʲ. -/
def innerRadius (j : ℕ) : ℝ := 2 ^ j / (2 * Real.pi)

theorem innerRadius_pos (j : ℕ) : 0 < innerRadius j := by unfold innerRadius; positivity

theorem annulus_succ (j : ℕ) (u : 𝓢'(Space n, ℂ)) :
    IsVanishingOn (𝓕 (distribBlock (j+1) u) : 𝓢'(Space n, ℂ))
      (ball 0 (innerRadius j) ∪ (closedBall 0 (4 * innerRadius j))ᶜ) := by
  rw [distribBlock_eq]
  refine TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM (fun η h ↦ ?_) u
  rw [pieceSymbol_apply]
  have hp : 0 < 2 * Real.pi := by positivity
  rcases h with h|h
  · rw [mem_ball, dist_zero_right, innerRadius] at h
    rw [piece_zero_low (by rw [norm_xi, mul_comm]; exact ((lt_div_iff₀ hp).mp h).le),
      Complex.ofReal_zero]
  · rw [Set.mem_compl_iff, mem_closedBall, dist_zero_right, innerRadius, ← mul_div_assoc] at h
    have he := (div_lt_iff₀ hp).mp (lt_of_not_ge h)
    rw [piece_zero_high (by rw [norm_xi, mul_comm, pow_succ, pow_succ]; linarith),
      Complex.ofReal_zero]

theorem innerRadius_ratio (C : ℝ) (j k : ℕ) :
    (C / innerRadius j) ^ k = (C * (4 * Real.pi)) ^ k * dyadic (-(k : ℝ)) (j + 1) := by
  rw [dyadic_neg, dyadic_eq, Real.rpow_natCast, ← div_eq_mul_inv, ← div_pow]
  congr 1
  rw [innerRadius, pow_succ, div_div_eq_mul_div]
  ring

theorem reverse_lp_line :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) {R : ℝ}, 0 < R →
      ∀ f g : SpatialLp 1 p,
        IsVanishingOn (𝓕 (f : 𝓢'(Space 1, ℂ)) : 𝓢'(Space 1, ℂ))
          (ball 0 R ∪ (closedBall 0 (4 * R))ᶜ) →
        ∂^{fun _ : Fin k ↦ unitDir} (f : 𝓢'(Space 1, ℂ)) = (g : 𝓢'(Space 1, ℂ)) →
        ‖f‖ ≤ (C / R)^k * ‖g‖ := by
  let b : OrthonormalBasis Unit ℝ (Space 1) :=
    (OrthonormalBasis.singleton Unit ℝ).map lineCoord.symm
  have hb (t : Unit) : b t = unitDir := by
    unfold b
    rw [OrthonormalBasis.map_apply, OrthonormalBasis.singleton_apply]
    rfl
  obtain ⟨C,hC,h⟩ := b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) 4
  refine ⟨C,hC,?_⟩
  intro p hp k R hR f g ha hd
  have hn := h (p := p) k hR f (fun _ ↦ g) ha (by
    intro a
    have hm : ⇑b ∘ a = fun _ ↦ unitDir := funext fun t ↦ hb (a t)
    rw [hm]
    exact hd)
  rw [Fintype.sum_unique] at hn
  exact hn

end Strauss.Ten
