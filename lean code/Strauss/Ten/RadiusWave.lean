module

public import Strauss.Ten.Exterior

/-! Applying Lemma 2.A1 to both real components of the L² forcing. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {R t T τ σ : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable {h k : L2 n} {F : ℝ → L2 n}

def realPartLp (A : ℂ →L[ℝ] ℝ) : L2 n →L[ℝ] RealL2 n := A.compLpL 2 volume

theorem InRadius.realPart (hh : InRadius R (⇑h)) (A : ℂ →L[ℝ] ℝ) :
    ∀ᵐ x ∂volume, R < ‖x‖ → realPartLp A h x = 0 := by
  filter_upwards [hh,A.coeFn_compLpL h] with x hx hy
  intro hr
  rw [realPartLp,hy,hx hr,map_zero]

theorem split_L2 (h : L2 n) :
    embed (realPartLp Complex.reCLM h) + Complex.I • embed (realPartLp Complex.imCLM h) = h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (embed (realPartLp Complex.reCLM h))
    (Complex.I • embed (realPartLp Complex.imCLM h)),
    Lp.coeFn_smul Complex.I (embed (realPartLp Complex.imCLM h)),
    Complex.ofRealCLM.coeFn_compLpL (realPartLp Complex.reCLM h),
    Complex.ofRealCLM.coeFn_compLpL (realPartLp Complex.imCLM h),
    Complex.reCLM.coeFn_compLpL h,Complex.imCLM.coeFn_compLpL h] with x ha hs hr hi hr' hi'
  rw [ha,Pi.add_apply,hs,Pi.smul_apply]
  change (Complex.ofRealCLM.compLpL 2 volume (realPartLp Complex.reCLM h)) x +
    Complex.I • (Complex.ofRealCLM.compLpL 2 volume (realPartLp Complex.imCLM h)) x = h x
  rw [hr,hi,realPartLp,realPartLp,hr',hi',smul_eq_mul,mul_comm Complex.I]
  exact Complex.re_add_im _

theorem split_wave (t : ℝ) (h k : L2 n) :
    wave t (embed (realPartLp Complex.reCLM h)) (embed (realPartLp Complex.reCLM k)) +
    Complex.I • wave t (embed (realPartLp Complex.imCLM h)) (embed (realPartLp Complex.imCLM k)) =
    wave t h k := by
  conv_rhs => rw [← split_L2 h,← split_L2 k]
  simp only [wave_eq_propagators,map_add,map_smul,smul_add]
  abel

theorem wave_radius [Fact (0 < n)] (hR : 0 < R) (hh : InRadius R (⇑h)) (hk : InRadius R (⇑k))
    (ht : 0 ≤ t) : InRadius (R+t) (⇑(wave t h k)) := by
  have hw (A : ℂ →L[ℝ] ℝ) : InRadius (R+t)
      (⇑(wave t (embed (realPartLp A h)) (embed (realPartLp A k)))) :=
    wave_zero_outside hR (hh.realPart A) (hk.realPart A) ht
  rw [← split_wave]
  exact (hw Complex.reCLM).add ((hw Complex.imCLM).smul Complex.I)

end Strauss.Ten
