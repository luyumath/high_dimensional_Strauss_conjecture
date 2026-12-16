module

public import Strauss.High.WeightedFromFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conjugate symmetry in (2.4), including the zero frequency. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n : ℕ} {f g : SpatialTest n} {t : ℝ} {x : Space n}

theorem dataSpectrum_conj (f : SpatialTest n) (ξ : Space n) :
    conj (dataSpectrum f ξ) = dataSpectrum f (-ξ) := by
  rw [dataSpectrum_apply, dataSpectrum_apply, forwardRadian, forwardRadian, ← integral_conj]
  congr 1
  funext y
  simp [← Complex.exp_conj]

theorem waveSpectrum_conj (f g : SpatialTest n) (t : ℝ) (ξ : Space n) :
    conj (waveSpectrum (dataSpectrum f) (dataSpectrum g) t ξ) =
      waveSpectrum (dataSpectrum f) (dataSpectrum g) t (-ξ) := by
  simp only [waveSpectrum, map_add, map_mul, Complex.conj_ofReal, dataSpectrum_conj, norm_neg]

theorem inverseRadian_real {F : Space n → ℂ} (hs : ∀ ξ, conj (F ξ) = F (-ξ)) (x : Space n) :
    inverseRadian F x = ((inverseRadian F x).re : ℂ) := by
  symm
  apply (RCLike.conj_eq_iff_re (K := ℂ)).mp
  rw [inverseRadian, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine Eq.trans ?_ (integral_neg_eq_self (fun ξ => inversePhase x ξ * F ξ) volume)
  congr 1
  funext ξ
  simp [inversePhase, hs, ← Complex.exp_conj]

end Strauss.High.Grid
end
