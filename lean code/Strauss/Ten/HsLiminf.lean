module

public import Strauss.Ten.HsFatou
public import Strauss.Ten.HsNorm

/-! First realize the liminf of the Sobolev norms, then use the Fourier subsequence and Fatou. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def eHsNorm (s : ℝ) (f : FourierL2 V) : ℝ≥0∞ := eHsSq s f ^ (2:ℝ)⁻¹

theorem eHsNorm_sq (s : ℝ) (f : FourierL2 V) : eHsNorm s f ^ 2 = eHsSq s f := by
  rw [eHsNorm, ← ENNReal.rpow_two, ENNReal.rpow_inv_rpow two_ne_zero]

theorem eHsNorm_toReal (s : ℝ) (f : FourierL2 V) : (eHsNorm s f).toReal = hsNorm s f := by
  rw [eHsNorm, hsNorm, Real.sqrt_eq_rpow, one_div, ENNReal.toReal_rpow]

theorem eHsNorm_lt_top_iff (s : ℝ) (f : FourierL2 V) : eHsNorm s f < ⊤ ↔ MemHs s f := by
  rw [← eHsSq_lt_top_iff, ← eHsNorm_sq, ENNReal.pow_lt_top_iff]
  simp

theorem eHsNorm_liminf_subseq (s : ℝ) (u : ℕ → FourierL2 V) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun i ↦ eHsNorm s (u (φ i))) atTop
      (𝓝 (liminf (fun i ↦ eHsNorm s (u i)) atTop)) := by
  obtain ⟨ψ,h,hψ⟩ := exists_seq_tendsto_liminf
    (u := fun i ↦ eHsNorm s (u i)) (f := (atTop : Filter ℕ))
  obtain ⟨θ,hθ,hθ'⟩ := strictMono_subseq_of_tendsto_atTop hψ
  exact ⟨ψ ∘ θ,hθ',h.comp hθ.tendsto_atTop⟩

theorem eHsNorm_le_liminf (s : ℝ) {u : ℕ → FourierL2 V} {f : FourierL2 V}
    (hu : Tendsto u atTop (𝓝 f)) :
    eHsNorm s f ≤ liminf (fun i ↦ eHsNorm s (u i)) atTop := by
  obtain ⟨φ,hφ,h⟩ := eHsNorm_liminf_subseq s u
  rw [← ENNReal.pow_le_pow_left_iff (n := 2) two_ne_zero, eHsNorm_sq]
  exact eHsSq_fatou s (hu.comp hφ.tendsto_atTop)
    (ENNReal.Tendsto.pow (n := 2) h) (fun i ↦ (eHsNorm_sq s (u (φ i))).symm.le)

theorem eHsNorm_fatou (s : ℝ) {u : ℕ → FourierL2 V} {f : FourierL2 V}
    (hu : Tendsto u atTop (𝓝 f)) {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (hB : Tendsto B atTop (𝓝 b)) (hb : ∀ i, eHsNorm s (u i) ≤ B i) :
    eHsNorm s f ≤ b :=
  (eHsNorm_le_liminf s hu).trans
    ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq hB.liminf_eq)

end Strauss.Ten
