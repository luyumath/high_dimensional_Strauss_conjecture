module

public import Strauss.Ten.StrongTrace
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.Lp.TensorDensity

/-! Density of separated smooth compact tensors in weighted Fourier coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {σ : ℝ}

def compactHsValues (n : ℕ) (σ : ℝ) : Set (L2 n) :=
  (fun φ : 𝓢(Space n, ℂ) ↦ hsValue σ (φ.toLp 2 volume)) ''
    {φ | HasCompactSupport (⇑φ)}

theorem dense_compactHsValues (n : ℕ) (hσ : 0 ≤ σ) : Dense (compactHsValues n σ) := by
  intro g
  have hf := memHs_hsDown hσ g
  obtain ⟨φ,hc,ht⟩ := exists_compact_hs_approx hσ hf
  have hd := tendsto_hsLift (fun j ↦ memHs_schwartz hσ (φ j)) hf ht
  rw [← hsValue_eq hf,hsValue_hsDown] at hd
  exact mem_closure_iff_seq_limit.mpr ⟨_,fun j ↦
    ⟨φ j,hc j,hsValue_eq (memHs_schwartz hσ (φ j))⟩,hd⟩

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def compactTimeValues : Set (Lp ℝ 1 μ) :=
  (fun w : 𝓢(ℝ, ℝ) ↦ w.toLp 1 μ) '' {w | HasCompactSupport (⇑w)}

theorem dense_compactTimeValues : Dense (compactTimeValues μ) :=
  (SchwartzMap.denseRange_toLpCLM (F := ℝ) (μ := μ) ENNReal.one_ne_top).dense_image
    SchwartzMap.continuous_toLp SchwartzMap.dense_hasCompactSupport

def compactTensorValues (n : ℕ) (σ : ℝ) : Set (Lp (L2 n) 1 μ) :=
  {u | ∃ c ∈ compactHsValues n σ, ∃ w ∈ compactTimeValues μ,
    ((ContinuousLinearMap.lsmul ℝ ℝ).flip c).compLp w = u}

theorem dense_compactTensorValues (n : ℕ) (hσ : 0 ≤ σ) :
    Dense (Submodule.span ℝ (compactTensorValues μ n σ) : Set (Lp (L2 n) 1 μ)) :=
  Lp.dense_span_smul_tensors ENNReal.one_ne_top (dense_compactHsValues n hσ)
    (dense_compactTimeValues μ)

end Strauss.Ten
