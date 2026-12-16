module

public import Strauss.Ten.MassSum

/-! Lemma 5.A5(3). Common right hand side for the step integrals at a fixed base point. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s β A B v q x : ℝ} {w f g : ℝ → ℝ} {m : ℕ} {D : Set ℝ} {X : ℝ≥0∞}

def errorMass (s : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) (l : ℕ) : ℝ≥0∞ :=
  stepMass s (Ioi 0) (fun h ↦ |taylorError m w x (l*h)|)

def pointCharge (s β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (lineCharge s β m w x) + ∑ l ∈ Finset.range 5, errorMass s m w x l

theorem errorMass_eq (s : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) (l : ℕ) :
    errorMass s m w x l =
    ∫⁻ h in Ioi (0:ℝ), ENNReal.ofReal (taylorIntegrand s m w l x h) := rfl

theorem charge_le_point (s β : ℝ) (m : ℕ) (w : ℝ → ℝ) (x : ℝ) :
    ENNReal.ofReal (lineCharge s β m w x) ≤ pointCharge s β m w x :=
  le_self_add

theorem stepMass_errors (s β : ℝ) (m : ℕ) (hw : ContDiff ℝ ∞ w) (x : ℝ)
    (hd : D ⊆ Ioi 0) :
    stepMass s D (taylorErrorSum m w x) ≤ ENNReal.ofReal 5 * pointCharge s β m w x := by
  let v (l : ℕ) (h : ℝ) := |taylorError m w x (l*h)|
  have hv : ∀ l ∈ Finset.range 5, Measurable (v l) := by
    intro l _
    have hc : Continuous (fun h : ℝ ↦ (x, (l:ℝ)*h)) :=
      continuous_const.prodMk (continuous_const.mul continuous_id)
    exact ((continuous_taylorError m hw).comp hc).abs.measurable
  refine (stepMass_mono_set s _ hd).trans
    ((stepMass_sum s measurableSet_Ioi (Subset.refl _) (Finset.range 5) v hv).trans ?_)
  rw [Finset.card_range, ENNReal.ofReal_ofNat, Nat.cast_ofNat]
  exact mul_le_mul' le_rfl le_add_self

theorem scaled_sum_bound {U V : ℝ≥0∞} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : U ≤ ENNReal.ofReal A * X) (hv : V ≤ ENNReal.ofReal B * X) :
    U + V ≤ ENNReal.ofReal (A+B) * X := by
  rw [ENNReal.ofReal_add hA hB, add_mul]
  exact add_le_add hu hv

theorem charge_div_bound (hA : 0 ≤ A) (hq : 0 < q) (hv : v ≤ A * lineCharge s β m w x) :
    ENNReal.ofReal (v/q) ≤ ENNReal.ofReal (A/q) * pointCharge s β m w x := by
  calc
    _ ≤ ENNReal.ofReal (A/q * lineCharge s β m w x) := by
      rw [div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hv hq.le)
    _ ≤ _ := by
      rw [ENNReal.ofReal_mul (div_nonneg hA hq.le)]
      exact mul_le_mul' le_rfl (charge_le_point _ _ _ _ _)

theorem stepMass_scale_bound (c : ℝ) (hf : stepMass s D f ≤ ENNReal.ofReal A * X) :
    stepMass s D (fun h ↦ c * f h) ≤ ENNReal.ofReal (c^2*A) * X := by
  rw [stepMass_mul, ENNReal.ofReal_mul (sq_nonneg c), mul_assoc]
  exact mul_le_mul' le_rfl hf

theorem stepMass_add_bound (hD : MeasurableSet D) (hd : D ⊆ Ioi 0)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hm : Measurable f)
    (hf : stepMass s D f ≤ ENNReal.ofReal A * X) (hg : stepMass s D g ≤ ENNReal.ofReal B * X) :
    stepMass s D (fun h ↦ f h + g h) ≤ ENNReal.ofReal (2*(A+B)) * X := by
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_assoc]
  exact (stepMass_add s hD hd hm g).trans (mul_le_mul' le_rfl (scaled_sum_bound hA hB hf hg))

end Strauss.Ten
