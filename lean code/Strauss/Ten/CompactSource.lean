module

public import Strauss.Ten.DenseTensor

/-! Finite sums of separated smooth compact tensors give genuine spacetime functions. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ t T : ℝ}
variable {Φ Ψ : ℝ → 𝓢(Space n, ℂ)}

def CompactSource (Φ : ℝ → 𝓢(Space n, ℂ)) : Prop :=
  Continuous Φ ∧ ContDiff ℝ ∞ (fun z : ℝ × Space n ↦ Φ z.1 z.2) ∧
    HasCompactSupport (fun z : ℝ × Space n ↦ Φ z.1 z.2)

theorem compactSource_zero (n : ℕ) : CompactSource (0 : ℝ → 𝓢(Space n, ℂ)) := by
  refine ⟨continuous_const,?_,?_⟩
  · simp only [Pi.zero_apply,zero_apply]
    exact contDiff_const
  · simp only [Pi.zero_apply,zero_apply]
    exact HasCompactSupport.zero

theorem CompactSource.add (h : CompactSource Φ) (g : CompactSource Ψ) :
    CompactSource (Φ + Ψ) := by
  refine ⟨h.1.add g.1,?_,?_⟩
  · simp only [Pi.add_apply,add_apply]
    exact h.2.1.add g.2.1
  · simp only [Pi.add_apply,add_apply]
    exact h.2.2.add g.2.2

theorem CompactSource.smul (h : CompactSource Φ) (a : ℝ) : CompactSource (a • Φ) := by
  refine ⟨continuous_const.smul h.1,?_,?_⟩
  · simp only [Pi.smul_apply,smul_apply]
    exact (contDiff_const (c := a)).smul h.2.1
  · simp only [Pi.smul_apply,smul_apply]
    exact h.2.2.smul_left (f := fun _ ↦ a)

theorem compactSource_tensor (w : 𝓢(ℝ, ℝ)) (φ : 𝓢(Space n, ℂ))
    (hw : HasCompactSupport (⇑w)) (hφ : HasCompactSupport (⇑φ)) :
    CompactSource (fun t ↦ w t • φ) := by
  refine ⟨w.continuous.smul continuous_const,?_,?_⟩
  · simp only [smul_apply]
    exact ((w.smooth ⊤).comp contDiff_fst).smul ((φ.smooth ⊤).comp contDiff_snd)
  · apply HasCompactSupport.of_support_subset_isCompact (hw.prod hφ)
    intro z hz
    rw [Function.mem_support,smul_apply] at hz
    exact ⟨subset_tsupport w (show w z.1 ≠ 0 from fun he ↦ hz (by rw [he,zero_smul])),
      subset_tsupport φ (show φ z.2 ≠ 0 from fun he ↦ hz (by rw [he,smul_zero]))⟩

end Strauss.Ten
