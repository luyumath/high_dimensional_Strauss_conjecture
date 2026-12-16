module

public import Strauss.Ten.BandFar

/-! Schwartz density and a uniform common bound for both endpoint norms in 5.A8. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def bandSize {E : Type*} [NormedAddCommGroup E] (s : Finset ℤ) (f : ℤ → E) : ℝ :=
  √(∑ j ∈ s, ‖f j‖^2)

theorem bandSize_sq {E : Type*} [NormedAddCommGroup E] (s : Finset ℤ) (f : ℤ → E) :
    bandSize s f ^ 2 = ∑ j ∈ s, ‖f j‖^2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem continuous_bandSize {E : Type*} [NormedAddCommGroup E] (s : Finset ℤ) :
    Continuous (bandSize (E := E) s) :=
  Real.continuous_sqrt.comp (continuous_finsetSum s fun j _ ↦ (continuous_apply j).norm.pow 2)

def bandConstant := 8 * (1 + qCost)

theorem bandConstant_pos : 0 < bandConstant := by
  unfold bandConstant
  have := qCost_nonneg
  positivity

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

def bandSum (hr : r ≠ ⊤) (s : Finset ℤ) (f : ℤ → SpatialLp 10 r) :=
  ∑ j ∈ s, qLp hr j (f j)

theorem continuous_bandSum (hr : r ≠ ⊤) (s : Finset ℤ) : Continuous (bandSum hr s) :=
  continuous_finsetSum s fun j _ ↦ (qLp hr j).continuous.comp (continuous_apply j)

theorem band_bound_of_dense {X : Type*} (hr : r ≠ ⊤) (s : Finset ℤ)
    {T : X → SpatialLp 10 r} (hT : DenseRange T)
    (hb : ∀ g : ℤ → X, ‖bandSum hr s (T ∘ g)‖ ≤ bandConstant * bandSize s (T ∘ g))
    (f : ℤ → SpatialLp 10 r) :
    ‖bandSum hr s f‖ ≤ bandConstant * bandSize s f := by
  have hd : DenseRange (fun g : ℤ → X ↦ T ∘ g) :=
    DenseRange.piMap (f := fun _ : ℤ ↦ T) (fun _ ↦ hT)
  exact hd.induction_on (p := fun g ↦ ‖bandSum hr s g‖ ≤ bandConstant * bandSize s g) f
    (isClosed_le (continuous_bandSum hr s).norm
      (continuous_const.mul (continuous_bandSize s))) hb

theorem band_two_endpoint (s : Finset ℤ) (f : ℤ → L2 10) :
    ‖bandSum ENNReal.ofNat_ne_top s f‖ ≤ bandConstant * bandSize s f := by
  have hB : 0 ≤ bandSize s f := Real.sqrt_nonneg _
  refine le_of_sq_le_sq ((band_two s f).trans ?_) (mul_nonneg bandConstant_pos.le hB)
  rw [mul_pow,bandSize_sq]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  unfold bandConstant
  nlinarith [qCost_nonneg,sq_nonneg qCost]

theorem assembly_four_smooth (s : Finset ℤ) (g : ℤ → Schwartz10) :
    ‖bandSum ENNReal.ofNat_ne_top s (fun j ↦ (g j).toLp 4)‖ ≤
      bandConstant * bandSize s (fun j ↦ (g j).toLp 4) := by
  have hb : bandSq s (fun j ↦ qSmooth j (g j)) ≤ qCost ^ 2 * ∑ j ∈ s, ‖(g j).toLp 4‖ ^ 2 := by
    rw [bandSq,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [fourthNorm,← qLp_smooth (r := 4) ENNReal.ofNat_ne_top,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (qLp_bound _ _ _) _
  have h := (band_four_smooth (qSmooth_family g) s).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (by norm_num))
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq qCost_nonneg,← mul_assoc,fourthNorm,toLp_sum] at h
  simp only [bandSum,qLp_smooth]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by unfold bandConstant; linarith : 8 * qCost ≤ bandConstant) (Real.sqrt_nonneg _))

theorem band_four (s : Finset ℤ) (f : ℤ → SpatialLp 10 4) :
    ‖bandSum ENNReal.ofNat_ne_top s f‖ ≤ bandConstant * bandSize s f :=
  band_bound_of_dense (r := 4) ENNReal.ofNat_ne_top s
    (SchwartzMap.denseRange_toLpCLM (p := 4) (F := ℂ) (E := Space 10) ENNReal.ofNat_ne_top) (assembly_four_smooth s) f

end Strauss.Ten
