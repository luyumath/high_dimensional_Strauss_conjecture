module

public import Strauss.Ten.SliceJet

/-! Bernstein and the product rule for a localized frequency block. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {r : ℝ≥0∞}

theorem sliceNorm_eq (r : ℝ≥0∞) {u : SliceBase n → ℝ → ℂ}
    (hu : Measurable (Function.uncurry u)) :
    sliceNorm r u = eLpNorm (Function.uncurry u) r ((sliceMeasure n).prod volume) :=
  (TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hu.aestronglyMeasurable).symm

variable (i : Fin (n + 1)) {η : ℝ → ℂ}

theorem measurable_sliceWindow_deriv (hη : ContDiff ℝ ∞ η)
    (g : 𝓢(Space (n + 1), ℂ)) (m : ℕ) :
    Measurable (Function.uncurry (fun w ↦ iteratedDeriv m (sliceWindow i η g w))) := by
  simp only [Function.uncurry_def, iteratedDeriv_sliceWindow i hη]
  refine Finset.measurable_fun_sum _ fun j _ ↦ ?_
  exact measurable_const.mul (measurable_sliceWindow i
    (hη.continuous_iteratedDeriv j (by simp)).measurable (axisJet i (m-j) g).continuous.measurable)

theorem sliceNorm_deriv_le (hη : ContDiff ℝ ∞ η) (hr : 1 ≤ r)
    (g : 𝓢(Space (n + 1), ℂ)) (m : ℕ) :
    sliceNorm r (fun w ↦ iteratedDeriv m (sliceWindow i η g w)) ≤
      ∑ j ∈ Finset.range (m + 1), ‖(m.choose j : ℂ)‖ₑ *
        sliceNorm r (sliceWindow i (iteratedDeriv j η) (axisJet i (m-j) g)) := by
  let U (j : ℕ) := Function.uncurry (sliceWindow i (iteratedDeriv j η) (axisJet i (m-j) g))
  have he : Function.uncurry (fun w ↦ iteratedDeriv m (sliceWindow i η g w)) =
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) • U j := by
    funext p
    rw [Finset.sum_apply]
    exact iteratedDeriv_sliceWindow i hη g m p.1 p.2
  rw [sliceNorm_eq r (measurable_sliceWindow_deriv i hη g m), he]
  refine (eLpNorm_sum_le hr).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [eLpNorm_const_smul, sliceNorm_eq r (measurable_sliceWindow i
    (hη.continuous_iteratedDeriv _ (by simp)).measurable (axisJet i (m-j) g).continuous.measurable)]

theorem dyadic_nat_mono {j m : ℕ} (h : j ≤ m) (ℓ : ℕ) :
    dyadic (j : ℝ) ℓ ≤ dyadic (m : ℝ) ℓ :=
  Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _))

theorem eLpNorm_schwartz {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V]
    [Measure.IsAddHaarMeasure (volume : Measure V)]
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (g : 𝓢(V, ℂ)) :
    eLpNorm g r volume = ‖g.toLp r‖ₑ := (Lp.eNorm_toLp (g.memLp r volume)).symm

variable [Fact (1 ≤ r)]

theorem axisJet_bound (r : ℝ≥0∞) [Fact (1 ≤ r)] (j : ℕ) :
    ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ ℓ : ℕ, ∀ v : 𝓢(Space (n + 1), ℂ),
      eLpNorm (axisJet i j (smoothBlock ℓ v)) r volume ≤
        D * ENNReal.ofReal (dyadic j ℓ) * ‖(smoothBlock ℓ v).toLp r‖ₑ := by
  obtain ⟨D,hD,h⟩ := smoothBlock_deriv_bound r
    (fun _ : Fin j ↦ EuclideanSpace.single i (1 : ℝ))
  refine ⟨ENNReal.ofReal D, ENNReal.ofReal_ne_top, fun ℓ v ↦ ?_⟩
  have hb := ENNReal.ofReal_le_ofReal (h ℓ v)
  rw [ENNReal.ofReal_mul (mul_pos hD (dyadic_pos _ _)).le,
    ENNReal.ofReal_mul hD.le, ofReal_norm, ofReal_norm] at hb
  rw [eLpNorm_schwartz]
  exact hb

theorem sliceNorm_deriv_block (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (ht : r ≠ ⊤) (m : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ ℓ : ℕ, ∀ v : 𝓢(Space (n + 1), ℂ),
      sliceNorm r (fun w ↦ iteratedDeriv m (sliceWindow i η (smoothBlock ℓ v) w)) ≤
        C * ENNReal.ofReal (dyadic m ℓ) * ‖(smoothBlock ℓ v).toLp r‖ₑ := by
  have hr : 1 ≤ r := Fact.out
  choose A hA ha using fun j ↦ sliceNorm_window_bound i
    (hη.continuous_iteratedDeriv j (by simp)) (compact_cutoff_deriv hc j)
  choose D hD hd using axisJet_bound i r
  let c (j : ℕ) := ‖(m.choose j : ℂ)‖ₑ * ENNReal.ofReal (A j) * D (m-j)
  refine ⟨∑ j ∈ Finset.range (m + 1), c j, ENNReal.sum_ne_top.mpr (fun j _ ↦
    ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top) (hD _)), ?_⟩
  intro ℓ v
  refine (sliceNorm_deriv_le i hη hr _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hb := ha j hr ht (axisJet i (m-j) (smoothBlock ℓ v)).continuous.measurable
  have hm := ENNReal.ofReal_le_ofReal (dyadic_nat_mono (Nat.sub_le m j) ℓ)
  have hh := (hd (m-j) ℓ v).trans (mul_le_mul_left (mul_le_mul_right hm _) _)
  refine (mul_le_mul_right (hb.trans (mul_le_mul_right hh _)) _).trans_eq ?_
  simp only [c, mul_assoc]

end Strauss.Ten
