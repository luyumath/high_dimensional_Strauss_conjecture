module

public import Strauss.Free.Wave
public import Strauss.Free.Vendor.TauCeti.Analysis.SpecialFunctions.Trigonometric.CosSqrt
public import Strauss.Free.Vendor.TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
open scoped ContDiff
namespace Strauss.Free
variable {n : ℕ}

/-- Lemma 2.A1 (1), written in powers of the squared frequency. -/
theorem hasSum_cosine (t : ℝ) (η : Space n) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * t ^ (2 * j) * (‖xi η‖ ^ 2) ^ j /
      (Nat.factorial (2 * j) : ℝ)) (cosine t η) := by
  simpa only [cosine, mul_pow, ← pow_mul, mul_assoc] using Real.hasSum_cos (t * ‖xi η‖)

theorem hasSum_sine (t : ℝ) (η : Space n) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * t ^ (2 * j + 1) * (‖xi η‖ ^ 2) ^ j /
      (Nat.factorial (2 * j + 1) : ℝ)) (sine t η) := by
  by_cases h : η = 0
  · subst η
    have hs := hasSum_single (f := fun j : ℕ ↦
      (-1 : ℝ) ^ j * t ^ (2 * j + 1) * (‖xi (0 : Space n)‖ ^ 2) ^ j /
        (Nat.factorial (2 * j + 1) : ℝ)) 0 (by
          intro j hj
          simp [xi, zero_pow hj])
    simpa only [sine_zero_frequency, mul_zero, zero_add, pow_zero, pow_one,
      one_mul, mul_one, Nat.factorial_one, Nat.cast_one, div_one] using hs
  rw [sine_eq_div t h]
  have hp : ‖xi η‖ ≠ 0 := by rw [norm_xi]; positivity
  convert (Real.hasSum_sin (t * ‖xi η‖)).div_const ‖xi η‖ using 1
  ext j
  rw [mul_pow, ← pow_mul, pow_succ ‖xi η‖]
  field_simp

/-- Differentiate the even series in its scalar argument, including the constant
term of the differentiated series at zero. -/
theorem sinc_eq_deriv_cosSqrt (r : ℝ) :
    Real.sinc r = -2 * deriv TauCeti.cosSqrt (r ^ 2) := by
  by_cases hr : r = 0
  · simp [hr, TauCeti.deriv_cosSqrt_zero]
    norm_num
  have hd := (TauCeti.analyticOnNhd_cosSqrt (r ^ 2) (Set.mem_univ _)).differentiableAt.hasDerivAt
  have hc := hd.comp (h := fun y : ℝ ↦ y ^ 2) r ((hasDerivAt_id' r).pow 2)
  have he : (fun y : ℝ ↦ TauCeti.cosSqrt (y ^ 2)) = Real.cos := funext TauCeti.cosSqrt_sq
  rw [Function.comp_def, he] at hc
  have hu := hc.unique (Real.hasDerivAt_cos r)
  rw [Real.sinc_of_ne_zero hr, div_eq_iff hr]
  norm_num at hu
  rw [← neg_neg (Real.sin r), ← hu]
  ring

theorem contDiff_phase_sq :
    ContDiff ℝ ∞ (fun z : ℝ × Space n ↦ (z.1 * ‖xi z.2‖) ^ 2) := by
  simp_rw [mul_pow]
  have hx : ContDiff ℝ ∞ (fun z : ℝ × Space n ↦ xi z.2) := by
    unfold xi
    fun_prop
  exact (contDiff_fst.pow 2).mul (hx.norm_sq ℝ)

theorem contDiff_cosine :
    ContDiff ℝ ∞ (fun z : ℝ × Space n ↦ cosine z.1 z.2) := by
  simpa only [Function.comp_def, TauCeti.cosSqrt_sq, cosine] using
    TauCeti.contDiff_cosSqrt.comp (contDiff_phase_sq (n := n))

theorem contDiff_sine :
    ContDiff ℝ ∞ (fun z : ℝ × Space n ↦ sine z.1 z.2) := by
  have hd : ContDiff ℝ ∞ (deriv TauCeti.cosSqrt) :=
    (contDiff_infty_iff_deriv.mp TauCeti.contDiff_cosSqrt).2
  simp_rw [sine, sinc_eq_deriv_cosSqrt]
  exact contDiff_fst.mul (contDiff_const.mul (hd.comp contDiff_phase_sq))

theorem hasDerivAt_sine (t : ℝ) (η : Space n) :
    HasDerivAt (fun r ↦ sine r η) (cosine t η) t := by
  simpa only [sine, cosine, mul_comm ‖xi η‖] using Real.hasDerivAt_mul_sinc_mul ‖xi η‖ t

theorem hasDerivAt_cosine (t : ℝ) (η : Space n) :
    HasDerivAt (fun r ↦ cosine r η) (-(‖xi η‖ ^ 2) * sine t η) t := by
  have he := ((hasDerivAt_id' t).mul_const ‖xi η‖).cos
  apply he.congr_deriv
  rw [← Real.mul_sinc (t * ‖xi η‖), sine]
  ring

theorem hasDerivAt_cosine_velocity (t : ℝ) (η : Space n) :
    HasDerivAt (fun r ↦ -(‖xi η‖ ^ 2) * sine r η)
      (-(‖xi η‖ ^ 2) * cosine t η) t :=
  (hasDerivAt_sine t η).const_mul _

theorem initial_multipliers (η : Space n) :
    cosine 0 η = 1 ∧ sine 0 η = 0 ∧
    HasDerivAt (fun t ↦ cosine t η) 0 0 ∧ HasDerivAt (fun t ↦ sine t η) 1 0 := by
  have hc := hasDerivAt_cosine 0 η
  have hs := hasDerivAt_sine 0 η
  simp [cosine, sine] at hc hs ⊢
  exact ⟨hc, hs⟩

end Strauss.Free
