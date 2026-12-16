module

public import Strauss.Ten.Block
public import Strauss.Ten.Vendor.PDE.Spaces.Sobolev.Fractional.WholeSpace.Translation
public import Strauss.Free.Vendor.FunctionSpaces.Analysis.Differences.Differences

/-! Lemma 5.A2. Forward differences on L² and their fixed-step Fourier transform. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis SobolevSpace.Fractional
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

abbrev FourierL2 (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  Lp ℂ 2 (volume : Measure V)

/-- Iteration of the forward difference, acting on equivalence classes. -/
def difference (r : ℕ) (y : V) (f : FourierL2 V) : FourierL2 V :=
  (fun u : FourierL2 V ↦ translateL2 ℂ (-y) u - u)^[r] f

theorem difference_succ (r : ℕ) (y : V) (f : FourierL2 V) :
    difference (r + 1) y f = translateL2 ℂ (-y) (difference r y f) - difference r y f :=
  Function.iterate_succ_apply' _ r f

theorem difference_ae (r : ℕ) (y : V) (f : FourierL2 V) :
    difference r y f =ᵐ[volume] Rd.higherDiff r y f := by
  induction r with
  | zero => exact Filter.EventuallyEq.rfl
  | succ r ih =>
    rw [difference_succ, Rd.higherDiff_def, Function.iterate_succ_apply', Rd.fwdDiff_eq_sub]
    refine (Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.sub ?_ ih)
    refine (translateL2_ae_eq ℂ (-y) _).trans ?_
    simp_rw [sub_neg_eq_add]
    exact Rd.ae_comp_add_right ih y

theorem difference_ae_of_eq {f : FourierL2 V} {g : V → ℂ} (h : f =ᵐ[volume] g)
    (r : ℕ) (y : V) : difference r y f =ᵐ[volume] Rd.higherDiff r y g :=
  (difference_ae r y f).trans (Rd.higherDiff_congr_ae h r y)

theorem fourier_difference (r : ℕ) (y : V) (f : FourierL2 V) :
    (𝓕 (difference r y f) : FourierL2 V) =ᵐ[volume] fun η ↦
      (fourierCharFn y η - 1) ^ r * (𝓕 f : FourierL2 V) η := by
  induction r with
  | zero =>
    simp only [pow_zero, one_mul]
    exact Filter.EventuallyEq.rfl
  | succ r ih =>
    rw [difference_succ]
    refine (coeFn_fourier_translateL2_sub y (difference r y f)).trans ?_
    filter_upwards [ih] with η hη
    rw [hη, smul_eq_mul, ← mul_assoc, pow_succ']

/-- The coordinate in the paper's frequency variable. -/
def coordFreq (b η : V) : ℝ := ⟪b, (2 * Real.pi) • η⟫

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem fourierCharFn_axis (b η : V) (h : ℝ) :
    fourierCharFn (h • b) η = Complex.exp (Complex.I * ((h * coordFreq b η : ℝ) : ℂ)) := by
  rw [fourierCharFn_apply, Real.fourierChar_apply, coordFreq,
    real_inner_smul_left, real_inner_smul_right, mul_left_comm (2 * Real.pi), mul_comm _ Complex.I]

theorem fourier_fourth (b : V) (h : ℝ) (f : FourierL2 V) :
    (𝓕 (difference 4 (h • b) f) : FourierL2 V) =ᵐ[volume] fun η ↦
      (Complex.exp (Complex.I * ((h * coordFreq b η : ℝ) : ℂ)) - 1) ^ 4 *
        (𝓕 f : FourierL2 V) η := by
  simpa only [fourierCharFn_axis] using fourier_difference 4 (h • b) f

def chord (t : ℝ) : ℝ := ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖

theorem enorm_fourth_sq (b : V) (h : ℝ) (f : FourierL2 V) :
    ‖difference 4 (h • b) f‖ₑ ^ 2 = ∫⁻ η,
      ENNReal.ofReal (chord (h * coordFreq b η) ^ 8) * ‖(𝓕 f : FourierL2 V) η‖ₑ ^ 2 := by
  have hf := Rd.enorm_sq_eq_lintegral_of_fourier_ae_eq
    (g := f) (h := difference 4 (h • b) f)
    (w := fun η ↦ (Complex.exp (Complex.I * ((h * coordFreq b η : ℝ) : ℂ)) - 1) ^ 4)
    (fourier_fourth b h f)
  simp only [norm_pow, ← pow_mul] at hf
  exact hf

theorem enorm_fourth_eq_physical {f : FourierL2 V} {g : V → ℂ} (hf : f =ᵐ[volume] g)
    (y : V) :
    ‖difference 4 y f‖ₑ ^ 2 = ∫⁻ x, ‖Rd.higherDiff 4 y g x‖ₑ ^ 2 := by
  rw [Rd.enorm_sq_eq_lintegral]
  exact lintegral_congr_ae ((difference_ae_of_eq hf 4 y).mono fun _ hx ↦
    congrArg (fun z : ℂ ↦ ‖z‖ₑ ^ 2) hx)

end Strauss.Ten
