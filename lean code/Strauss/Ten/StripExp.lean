module

public import Strauss.Ten.StripPair

/-! Finite exponential expansion and the closed-strip bound in 5.A8 (3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



open Complex.HadamardThreeLines

variable (s : Finset ℤ) (c : ℤ → ℝ) (f : ℤ → BandSimple) (g : BandSimple) (θ a b : ℝ)

def bandAnalytic (z : ℂ) : ℂ :=
  bandPair s c (fun j ↦ stripPower (expo θ a z) (f j)) (stripPower (expo θ b z) g)

theorem bandAnalytic_self : bandAnalytic s c f g θ a b θ = bandPair s c f g := by
  simp only [bandAnalytic,expo_self,stripPower_one]

def bandMatrix (j : ℤ) (d e : ℂ) : ℂ :=
  ∫ x, stripMap j (fiberInd (f j).val d) x * fiberInd g.val e x

theorem bandAnalytic_sum (z : ℂ) :
    bandAnalytic s c f g θ a b z = ∑ j ∈ s, (c j : ℂ) *
      ∑ d ∈ (f j).val.range, ∑ e ∈ g.val.range,
        powSign (expo θ a z) d * powSign (expo θ b z) e * bandMatrix f g j d e := by
  refine Finset.sum_congr rfl fun j _ ↦ congrArg ((c j : ℂ) * ·) ?_
  exact integral_map_powSign_eq_sum (stripMap j) (f j).val g.val _ _
    (fun _ _ hd _ _ he ↦ stripMap_fiber j (f j) g hd he)

theorem bandAnalytic_entire : Differentiable ℂ (bandAnalytic s c f g θ a b) := by
  rw [funext (bandAnalytic_sum s c f g θ a b)]
  simp only [expo,powSign]
  fun_prop

theorem bandAnalytic_bounded (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    BddAbove ((norm ∘ bandAnalytic s c f g θ a b) '' verticalClosedStrip 0 1) := by
  refine ⟨∑ j ∈ s, ‖(c j : ℂ)‖ * ∑ d ∈ (f j).val.range, ∑ e ∈ g.val.range,
    Real.exp ((1 + |a|) * |Real.log ‖d‖|) * Real.exp ((1 + |b|) * |Real.log ‖e‖|) *
      ‖bandMatrix f g j d e‖, ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have hz' : z.re ∈ Set.Icc (0 : ℝ) 1 := hz
  rw [Function.comp_apply,bandAnalytic_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun d _ ↦ (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun e _ ↦ ?_))) (norm_nonneg _)
  rw [norm_mul,norm_mul]
  gcongr
  · exact norm_powSign_expo_le hθ hz' d
  · exact norm_powSign_expo_le hθ hz' e

theorem band_three_lines (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) {C : ℝ} (hC : 0 ≤ C)
    (h₀ : ∀ z : ℂ, z.re = 0 → ‖bandAnalytic s c f g θ a b z‖ ≤ C)
    (h₁ : ∀ z : ℂ, z.re = 1 → ‖bandAnalytic s c f g θ a b z‖ ≤ C) :
    ‖bandPair s c f g‖ ≤ C := by
  have h := norm_le_interp_of_mem_verticalClosedStrip₀₁' (bandAnalytic s c f g θ a b)
    (z := (θ : ℂ)) (by simp [verticalClosedStrip,hθ.1.le,hθ.2.le])
    (bandAnalytic_entire s c f g θ a b).diffContOnCl
    (bandAnalytic_bounded s c f g θ a b hθ) h₀ h₁
  rwa [bandAnalytic_self,Complex.ofReal_re,← Real.rpow_add_of_nonneg hC
    (sub_nonneg.mpr hθ.2.le) hθ.1.le,sub_add_cancel,Real.rpow_one] at h

end Strauss.Ten
