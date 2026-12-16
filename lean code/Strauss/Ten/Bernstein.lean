module

public import Strauss.Ten.BandSupport

/-! Lemma 5.A1. Differentiating the reproducing kernel and applying Young's inequality. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped LineDeriv ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {N : ℝ} {k : ℕ}

/-- The exponent of the kernel. For p = 1, q = ∞ it is ∞. -/
def youngIndex (p q : ℝ≥0∞) : ℝ≥0∞ := (1 + q⁻¹ - p⁻¹)⁻¹

theorem youngIndex_spec (hpq : p ≤ q) :
    1 ≤ youngIndex p q ∧ p⁻¹ + (youngIndex p q)⁻¹ = 1 + q⁻¹ ∧
    (youngIndex p q).toReal⁻¹ = 1 + q.toReal⁻¹ - p.toReal⁻¹ := by
  have hp : p⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr Fact.out
  have hq : q⁻¹ ≤ p⁻¹ := ENNReal.inv_le_inv.mpr hpq
  have hl : p⁻¹ ≤ 1 + q⁻¹ := hp.trans le_self_add
  have hn : q⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le
    (Fact.out : 1 ≤ q)).ne'
  refine ⟨ENNReal.one_le_inv.mpr (tsub_le_iff_right.mpr (add_le_add le_rfl hq)), ?_, ?_⟩
  · rw [youngIndex, inv_inv, add_tsub_cancel_of_le hl]
  · rw [youngIndex, ← ENNReal.toReal_inv, inv_inv, ENNReal.toReal_sub_of_le hl
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hn⟩), ENNReal.toReal_add ENNReal.one_ne_top hn,
      ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_one]

theorem band_convolution (hN : 0 < N) (f : SpatialLp n p)
    (hf : BandLimited N (f : 𝓢'(Space n, ℂ))) :
    f =ᵐ[volume] MeasureTheory.convolution (bandKernel hN : Space n → ℂ) (f : Space n → ℂ)
      (ContinuousLinearMap.lsmul ℂ ℂ) volume := by
  obtain ⟨g, hg, hc, _⟩ := kernel_young (q := p) (a := 1) le_rfl
    (by rw [inv_one, add_comm]) (bandKernel hN) f
  rw [band_reproduce hN hf] at hg
  exact (show f = g from Rd.eq_of_toTemperedDistribution_eq hg).symm ▸ hc

/-- The kernel norm and the power of N before eliminating the auxiliary exponent. -/
theorem bernstein_kernel {a : ℝ≥0∞} (ha : 1 ≤ a) (hpqa : p⁻¹ + a⁻¹ = 1 + q⁻¹)
    (hN : 0 < N) (f : SpatialLp n p) (hf : BandLimited N (f : 𝓢'(Space n, ℂ)))
    (m : Fin k → Space n) :
    ∃ g : SpatialLp n q, ∂^{m} (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) ∧
      g =ᵐ[volume] MeasureTheory.convolution (∂^{m} (bandKernel hN) : 𝓢(Space n, ℂ))
        (f : Space n → ℂ) (ContinuousLinearMap.lsmul ℂ ℂ) volume ∧
      ‖g‖ ≤ N ^ ((n : ℝ) + (k : ℝ) - n / a.toReal) *
        (eLpNorm (∂^{m} Rd.lpKernelS : 𝓢(Space n, ℂ)) a volume).toReal * ‖f‖ := by
  obtain ⟨g, hg, hc, hn⟩ := kernel_young ha hpqa (∂^{m} (bandKernel hN)) f
  rw [← iterated_deriv_kernel_multiplier, band_reproduce hN hf] at hg
  rw [bandKernel, norm_deriv_kernel_scale hN] at hn
  exact ⟨g, hg, hc, hn⟩

/-- The constant is chosen before N and the input function. -/
theorem bernstein (hpq : p ≤ q) (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ f : SpatialLp n p,
      BandLimited N (f : 𝓢'(Space n, ℂ)) → ∃ g : SpatialLp n q,
      ∂^{m} (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ C * N ^ ((k : ℝ) + n * (p.toReal⁻¹ - q.toReal⁻¹)) * ‖f‖ := by
  obtain ⟨ha, he, hr⟩ := youngIndex_spec hpq
  let A := (eLpNorm (∂^{m} Rd.lpKernelS : 𝓢(Space n, ℂ)) (youngIndex p q) volume).toReal
  refine ⟨max 1 A, lt_max_of_lt_left one_pos, fun N hN f hf ↦ ?_⟩
  obtain ⟨g, hg, _, hn⟩ := bernstein_kernel ha he hN f hf m
  have hexp : (n : ℝ) + (k : ℝ) - n / (youngIndex p q).toReal =
      k + (n : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) := by
    rw [div_eq_mul_inv, hr]
    ring
  rw [hexp, mul_comm (N ^ _)] at hn
  exact ⟨g, hg, hn.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 A) (by positivity)) (norm_nonneg _))⟩

/-- Coordinate derivatives, with repetitions represented by a list of indices of length k. -/
theorem bernstein_coord (hpq : p ≤ q) (i : Fin k → Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 0 < N → ∀ f : SpatialLp n p,
      BandLimited N (f : 𝓢'(Space n, ℂ)) → ∃ g : SpatialLp n q,
      ∂^{fun j ↦ EuclideanSpace.single (i j) (1 : ℝ)} (f : 𝓢'(Space n, ℂ)) =
        (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ C * N ^ ((k : ℝ) + n * (p.toReal⁻¹ - q.toReal⁻¹)) * ‖f‖ :=
  bernstein hpq (fun j ↦ EuclideanSpace.single (i j) (1 : ℝ))

end Strauss.Ten
