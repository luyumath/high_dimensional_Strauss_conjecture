module

public import Strauss.Ten.StripData

/-! Bilinear integration with no conjugation and the compatible simple-function restrictions of Qⱼ. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter TauCeti.StripSimple
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free



/-- The values of the extension outside L² will not enter any estimate. -/
def stripMap (j : ℤ) :
    SimpleFunc (Space 10) ℂ →ₗ[ℂ] (Space 10 →ₘ[volume] ℂ) :=
  (ContinuousLinearMap.exists_stripMap_eq_toLp
    (qLp (r := 2) ENNReal.ofNat_ne_top j)).choose

theorem stripMap_eq (j : ℤ) (u : SimpleFunc (Space 10) ℂ) (hu : MemLp u 2 volume) :
    stripMap j u = qLp ENNReal.ofNat_ne_top j (hu.toLp u) :=
  (ContinuousLinearMap.exists_stripMap_eq_toLp
    (qLp (r := 2) ENNReal.ofNat_ne_top j)).choose_spec u hu

theorem stripMap_fiber (j : ℤ) (u v : BandSimple) {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) :
    Integrable (fun x ↦ stripMap j (fiberInd u.val c) x * fiberInd v.val d x) volume := by
  have h : ∀ (a : BandSimple) (e : ℂ), e ≠ 0 → MemLp (fiberInd a.val e) 2 volume := by
    intro a e he
    apply memLp_fiberInd a.val (w := 1) he
    rw [map_powSign_one]
    exact simple_mem ENNReal.ofNat_ne_top a
  rw [stripMap_eq j _ (h u c hc)]
  exact (Lp.memLp _).integrable_mul (h v d hd)

def bandPair (s : Finset ℤ) (c : ℤ → ℝ) (f : ℤ → BandSimple) (g : BandSimple) : ℂ :=
  ∑ j ∈ s, (c j : ℂ) * ∫ x, stripMap j (f j).val x * g.val x

variable {r q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ q)]

theorem stripMap_ae (hr : r ≠ ⊤) (j : ℤ) (u : BandSimple) :
    stripMap j u.val =ᵐ[volume] qLp hr j (simpleLp hr u) := by
  have h := simple_mem (r := 2) ENNReal.ofNat_ne_top u
  rw [stripMap_eq j _ h]
  exact qLp_consistent ENNReal.ofNat_ne_top hr j (h.coeFn_toLp.trans (simpleLp_ae hr u).symm)

def stripInputs (hr : r ≠ ⊤) (c : ℤ → ℝ) (f : ℤ → BandSimple) (j : ℤ) : SpatialLp 10 r :=
  (c j : ℂ) • simpleLp hr (f j)

theorem bandPair_integral [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤) (s : Finset ℤ)
    (c : ℤ → ℝ) (f : ℤ → BandSimple) (g : BandSimple) :
    bandPair s c f g = ∫ x, bandSum hr s (stripInputs hr c f) x * g.val x := by
  let y (j : ℤ) := qLp hr j (stripInputs hr c f j)
  have hi (j : ℤ) (_ : j ∈ s) : Integrable (fun x ↦ y j x * g.val x) volume :=
    (Lp.memLp (y j)).integrable_mul (simple_mem hq g)
  calc
    _ = ∑ j ∈ s, ∫ x, y j x * g.val x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← integral_const_mul]
      simp only [y,stripInputs,map_smul]
      apply integral_congr_ae
      filter_upwards [stripMap_ae hr j (f j),Lp.coeFn_smul (c j : ℂ) (qLp hr j (simpleLp hr (f j)))]
        with x hx hy
      rw [hx,hy,Pi.smul_apply,smul_eq_mul,mul_assoc]
    _ = ∫ x, ∑ j ∈ s, y j x * g.val x := (integral_finsetSum s hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_finsetSum s y] with x hx
      change _ = (∑ j ∈ s, y j) x * g.val x
      rw [hx,Finset.sum_apply,Finset.sum_mul]

theorem bandPair_bound [r.HolderConjugate q] (hr : r ≠ ⊤) (hq : q ≠ ⊤) (s : Finset ℤ)
    (c : ℤ → ℝ) (f : ℤ → BandSimple) (g : BandSimple) :
    ‖bandPair s c f g‖ ≤ ‖bandSum hr s (stripInputs hr c f)‖ * ‖simpleLp hq g‖ := by
  rw [bandPair_integral hr hq,Lp.norm_def,simpleLp_norm,← ENNReal.toReal_mul]
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (Lp.memLp (bandSum hr s (stripInputs hr c f))).eLpNorm_ne_top
      (simple_mem hq g).eLpNorm_ne_top)
    (TauCeti.enorm_integral_mul_le (p := r) (q := q))
  rwa [toReal_eNorm] at h

end Strauss.Ten
