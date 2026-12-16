module

public import Strauss.Ten.DuhamelGreen

/-! Adding the homogeneous solution with the boundary signs of (1.3). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set TauCeti

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {t a b T σ : ℝ} {J : Set ℝ}
variable {U V A F P Q R B : ℝ → L2 n}

variable {h k g l : L2 n}

theorem free_green_zero (hT : 0 ≤ T) (hh : HasLap h g) (hk : HasLap k l)
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T))
    (hz : P T = 0) (hz' : Q T = 0) :
    (∫ t, inner ℂ (B t) (wave t h k) ∂closedTime 0 T) =
      inner ℂ (P 0) k - inner ℂ (Q 0) h := by
  have hu := isWaveSolutionOn_waveCosPropagator_add_waveSinPropagator
    (f := h) (g := k) (h₁ := g) (h₂ := l) hh hk (Icc 0 T)
  simpa only [wave_eq_propagators,Pi.zero_apply,inner_zero_right,sub_zero,
    waveSinPropagator_zero,waveCosPropagator_zero,ContinuousLinearMap.id_apply,
    zero_apply,zero_add,add_zero] using
    wave_initial_green hT hu hp (continuous_const (y := (0 : L2 n))).continuousOn hb hz hz'

theorem mild_green_zero (hσ : 0 ≤ σ) (hT : 0 ≤ T) (hh : HasLap h g) (hk : HasLap k l)
    (hF : IntegrableHs σ F (closedTime 0 T))
    (hp : IsWaveSolutionOn P Q R B (Icc 0 T)) (hb : ContinuousOn B (Icc 0 T))
    (hz : P T = 0) (hz' : Q T = 0) :
    (∫ t, inner ℂ (B t) (wave t h k + duhamel F t) - inner ℂ (P t) (F t) ∂closedTime 0 T) =
      inner ℂ (P 0) k - inner ℂ (Q 0) h := by
  have hP : ContinuousOn P (Icc 0 T) :=
    fun t ht ↦ (hp.hasDerivWithinAt t ht).continuousWithinAt
  have hf := integrable_of_integrableHs hσ hF
  have hd : Integrable (fun t ↦ inner ℂ (B t) (duhamel F t) - inner ℂ (P t) (F t))
      (closedTime 0 T) := (time_inner_integrable hb (duhamel_time_integrable hT hf)).sub
    (time_inner_integrable hP hf)
  have hw : Integrable (fun t ↦ wave t h k) (closedTime 0 T) :=
    (continuous_wave_L2 h k).continuousOn.integrableOn_compact isCompact_Icc
  simp only [inner_add_right,add_sub_assoc]
  rw [integral_add (time_inner_integrable hb hw) hd,free_green_zero hT hh hk hp hb hz hz',
    duhamel_green_zero hσ hT hF hp hb hz hz',add_zero]

end Strauss.Ten
