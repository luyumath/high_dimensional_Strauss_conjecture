module

public import Strauss.Ten.Bernstein

/-! Applications of Lemma 5.A1 on actual dyadic blocks. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {k : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

theorem bandLimited_distribBlock (j : ℕ) (u : 𝓢'(Space n, ℂ)) :
    BandLimited (2 ^ j) (distribBlock j u) := by
  rw [bandLimited_iff, ← frequencyBall_eq, distribBlock_eq]
  refine TemperedDistribution.isVanishingOn_fourier_fourierMultiplierCLM (fun η h ↦ ?_) u
  change ¬ ‖xi η‖ ≤ 2 * 2 ^ j at h
  rw [pieceSymbol_apply, piece_zero_high (by rw [pow_succ, mul_comm]; exact (lt_of_not_ge h).le),
    Complex.ofReal_zero]

theorem bandLimited_blockLp (hp : p ≠ ⊤) (j : ℕ) (f : SpatialLp n p) :
    BandLimited (2 ^ j) (blockLp hp j f : 𝓢'(Space n, ℂ)) := by
  rw [← distribBlock_lp]
  exact bandLimited_distribBlock _ _

theorem bernstein_block (hpq : p ≤ q) (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : 𝓢'(Space n, ℂ), ∀ f : SpatialLp n p,
      distribBlock j u = (f : 𝓢'(Space n, ℂ)) → ∃ g : SpatialLp n q,
      ∂^{m} (distribBlock j u) = (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ C * dyadic ((k : ℝ) + n * (p.toReal⁻¹ - q.toReal⁻¹)) j * ‖f‖ := by
  obtain ⟨C, hC, hc⟩ := bernstein hpq m
  refine ⟨C, hC, fun j u f hf ↦ ?_⟩
  rw [dyadic_eq, hf]
  exact hc _ (by positivity) f (hf ▸ bandLimited_distribBlock j u)

theorem bernstein_same (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ u : 𝓢'(Space n, ℂ), ∀ f : SpatialLp n p,
      distribBlock j u = (f : 𝓢'(Space n, ℂ)) → ∃ g : SpatialLp n p,
      ∂^{m} (distribBlock j u) = (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ C * dyadic k j * ‖f‖ := by
  simpa only [sub_self, mul_zero, add_zero] using bernstein_block (le_refl p) m

theorem bernstein_top (m : Fin k → Space n) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ f : SpatialLp n ⊤, ∃ g : SpatialLp n ⊤,
      ∂^{m} (distribBlock j (f : 𝓢'(Space n, ℂ))) = (g : 𝓢'(Space n, ℂ)) ∧
      ‖g‖ ≤ C * dyadic k j * ‖f‖ := by
  obtain ⟨C, hC, h⟩ := bernstein_same ⊤ m
  refine ⟨C * (1 + kernelBound n), mul_pos hC (add_pos_of_pos_of_nonneg one_pos
    (kernelBound_nonneg n)), fun j f ↦ ?_⟩
  obtain ⟨v, hv, hn⟩ := exists_blockLp_le j f
  obtain ⟨g, hg, hb⟩ := h j _ v hv
  refine ⟨g, hg, hb.trans ?_⟩
  calc
    _ ≤ C * dyadic k j * ((1 + kernelBound n) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        zero_le_one) (norm_nonneg _))) (mul_pos hC (dyadic_pos _ _)).le
    _ = _ := by ring

end Strauss.Ten
