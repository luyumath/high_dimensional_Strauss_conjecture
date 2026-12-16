module

public import Strauss.Ten.TestSlice
public import Strauss.Ten.Vendor.PDE.Analysis.MeasureTheory.Lp.TimeDerivative.Dominated

/-! Differentiating compact spacetime tests in the spatial Lᵣ norm. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {φ ψ : ℝ × Space n → ℂ}

theorem testSlice_derivative (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hψ : Continuous ψ) (hd : HasCompactSupport ψ)
    (hder : ∀ t x, HasDerivAt (fun τ ↦ φ (τ,x)) (ψ (t,x)) t)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ⊤) (t : ℝ) :
    HasDerivAt (testSlice hφ hc r) (testSlice hψ hd r t) t := by
  obtain ⟨C,hC⟩ := hd.exists_bound_of_continuous hψ
  let K := Prod.snd '' tsupport ψ
  have hK : IsCompact K := hd.image continuous_snd
  have hm : MemLp (K.indicator (fun _ ↦ C)) r volume :=
    memLp_indicator_const r hK.measurableSet.nullMeasurableSet C (Or.inr hK.measure_lt_top.ne)
  refine hasDerivAt_toLp_of_memLp_bound (u := fun τ x ↦ φ (τ,x)) (v := fun τ x ↦ ψ (τ,x))
    hr (testSlice_mem hφ hc r) (testSlice_mem hψ hd r t) hm univ_mem (convex_univ)
    (Eventually.of_forall fun x τ _ ↦ hder τ x) ?_
  filter_upwards with x
  intro τ _
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx]
    exact hC (τ,x)
  · rw [indicator_of_notMem hx,test_zero_off (φ := ψ) τ x hx,norm_zero]

end Strauss.Ten
