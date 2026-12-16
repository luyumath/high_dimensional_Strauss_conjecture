module

public import Strauss.Ten.Isolated
public import Mathlib.Algebra.Order.Chebyshev

/-! Lemma 5.A5(3). Positive step intervals and the elementary square inequalities before integration. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {ι : Type*} {f g : ℝ → ℝ} {D E : Set ℝ} {s : ℝ}

theorem stepMass_mono_set (s : ℝ) (f : ℝ → ℝ) (h : D ⊆ E) :
    stepMass s D f ≤ stepMass s E f :=
  lintegral_mono_set h

theorem stepMass_abs (s : ℝ) (D : Set ℝ) (f : ℝ → ℝ) :
    stepMass s D (fun h ↦ |f h|) = stepMass s D f := by
  simp only [stepMass, sq_abs]

theorem measurable_step_square (s : ℝ) (hf : Measurable f) :
    Measurable fun h ↦ ENNReal.ofReal (f h ^ 2 / h^(1+2*s)) :=
  ((hf.pow_const (2:ℕ)).div (measurable_id.pow_const (1+2*s))).ennreal_ofReal

theorem stepMass_add (s : ℝ) (hD : MeasurableSet D) (hd : D ⊆ Ioi 0) (hf : Measurable f)
    (g : ℝ → ℝ) :
    stepMass s D (fun h ↦ f h + g h) ≤ 2 * (stepMass s D f + stepMass s D g) := by
  unfold stepMass
  rw [← lintegral_add_left (measurable_step_square s hf),
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' hD (fun h hh ↦ ?_)
  have hn := Real.rpow_nonneg (le_of_lt (hd hh)) (1+2*s)
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (add_sq_le (a := f h) (b := g h)) hn)).trans_eq ?_
  rw [mul_div_assoc, add_div, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_add (div_nonneg (sq_nonneg _) hn) (div_nonneg (sq_nonneg _) hn)]
  norm_num

theorem stepMass_sum (s : ℝ) (hD : MeasurableSet D) (hd : D ⊆ Ioi 0)
    (S : Finset ι) (v : ι → ℝ → ℝ) (hv : ∀ i ∈ S, Measurable (v i)) :
    stepMass s D (fun h ↦ ∑ i ∈ S, v i h) ≤
      S.card * ∑ i ∈ S, stepMass s D (v i) := by
  unfold stepMass
  rw [← lintegral_finsetSum S (fun i hi ↦ measurable_step_square s (hv i hi)),
    ← lintegral_const_mul' _ _ (by simp)]
  refine setLIntegral_mono' hD (fun h hh ↦ ?_)
  have hn := Real.rpow_nonneg (le_of_lt (hd hh)) (1+2*s)
  refine (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (sq_sum_le_card_mul_sum_sq (s := S) (f := fun i ↦ v i h)) hn)).trans_eq ?_
  rw [mul_div_assoc, Finset.sum_div, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ ↦ div_nonneg (sq_nonneg _) hn)]

end Strauss.Ten
