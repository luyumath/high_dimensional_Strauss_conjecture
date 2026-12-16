module

public import Strauss.Ten.LocalHs
public import Strauss.Ten.ScalarDirect

/-! The scalar power on real-valued Schwartz functions written in complex coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Set Filter
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {p s : ℝ}

/-- Pointwise reality of a continuous representative. -/
def RealValued {X : Type*} (f : X → ℂ) : Prop := ∀ x, (f x).im = 0

theorem RealValued.ofReal_re {X : Type*} {f : X → ℂ} (hf : RealValued f) (x : X) :
    ((f x).re : ℂ) = f x := by
  apply Complex.ext
  · rfl
  · exact (hf x).symm

/-- The nonlinearity, to be evaluated at real-valued inputs. -/
def powerValue (p : ℝ) (z : ℂ) : ℂ := ((‖z‖ ^ p : ℝ) : ℂ)

theorem powerValue_real (p x : ℝ) : powerValue p (x : ℂ) = (absPower p x : ℂ) := by
  rw [powerValue, Complex.norm_real, Real.norm_eq_abs, absPower]

theorem powerValue_continuous (hp : 0 < p) : Continuous (powerValue p) :=
  Complex.continuous_ofReal.comp (continuous_norm.rpow_const (fun _ ↦ Or.inr hp.le))

theorem RealValued.eLpNorm_re {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (hf : RealValued f) (hm : AEStronglyMeasurable f μ) (r : ℝ≥0∞) :
    eLpNorm (fun x ↦ (f x).re) r μ = eLpNorm f r μ := by
  refine eLpNorm_congr_norm_ae (Complex.continuous_re.comp_aestronglyMeasurable hm) hm ?_
  exact Eventually.of_forall fun x ↦ (Complex.norm_real (f x).re).symm.trans
    (congrArg norm (hf.ofReal_re x))

theorem scalar_power_energy (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (v : 𝓢(ℝ, ℂ)), RealValued (⇑v) → MemHs s (v.toLp 2) →
      ∃ g : FourierL2 ℝ, g =ᵐ[volume] powerValue p ∘ ⇑v ∧
        eHsSq s g ≤ C * (eLpNorm v ⊤ volume ^ (p-1)) ^ 2 * eHsSq s (v.toLp 2) := by
  obtain ⟨C,hC,h⟩ := scalar_direct_sq hs hs' hp hsp
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,fun v hv hv' ↦ ?_⟩
  let w := fun x ↦ (v x).re
  have hm : MemLp w 2 volume := (v.memLp 2 volume).re
  have he : complexL2 hm = v.toLp 2 := by
    apply Lp.ext
    filter_upwards [complexL2_ae hm, v.coeFn_toLp 2 volume] with x hx hx'
    exact hx.trans ((hv.ofReal_re x).trans hx'.symm)
  have hw : MemHs s (complexL2 hm) := he.symm ▸ hv'
  obtain ⟨ht,hP,hg⟩ := h hm hw
  refine ⟨complexL2 hP, (complexL2_ae hP).trans ?_, ?_⟩
  · apply Eventually.of_forall
    intro x
    exact (powerValue_real p (w x)).symm.trans (congrArg (powerValue p) (hv.ofReal_re x))
  have hmax : ENNReal.ofReal (lineMax w) = eLpNorm v ⊤ volume := by
    rw [lineMax, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
    exact hv.eLpNorm_re v.continuous.aestronglyMeasurable _
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg _)), ofReal_hsNorm_sq hw, he,
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_pow (Real.rpow_nonneg (lineMax_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (lineMax_nonneg _) (sub_nonneg.mpr hp.le), hmax] at hg
  exact hg

end Strauss.Ten
