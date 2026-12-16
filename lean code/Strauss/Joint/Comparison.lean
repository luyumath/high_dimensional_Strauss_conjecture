module

public import Strauss.High.ComparisonSupport
public import Strauss.Free.Formula

/-! The comparison function in (1.6) and the free propagator in Section 2.2. -/

public section

open MeasureTheory FourierTransform Metric
open scoped SchwartzMap ContDiff

namespace Strauss.High.Grid

variable {n : ℕ}

/-- Equality of the two fields at every point, including the initial slice. -/
theorem comparisonWave_eq_realWave (f g : SpatialTest n) :
    comparisonWave f g = fun z => Free.realWave z.1 (realProfile f) (realProfile g) z.2 := by
  let h := realProfile f
  let k := realProfile g
  have hf : Free.complexify h = testSchwartz f := by ext x; rfl
  have hg : Free.complexify k = testSchwartz g := by ext x; rfl
  funext ⟨t, x⟩
  have hp : ⇑(Free.profile t (Free.complexify h) (Free.complexify k)) =
      fun η : Space n => Real.cos (2 * Real.pi * ‖η‖ * t) • (𝓕 (testSchwartz f)) η +
        (t * Real.sinc (2 * Real.pi * ‖η‖ * t)) • (𝓕 (testSchwartz g)) η := by
    funext η
    rw [Free.profile_apply, hf, hg, Free.cosine, Free.sine, Free.norm_xi,
      mul_comm t (2 * Real.pi * ‖η‖)]
  apply Complex.ofReal_injective
  rw [← comparisonWave_formula, spectrum_inversion, ← hp]
  change _ = Free.complexify (Free.realWave t h k) x
  rw [Free.complexify_realWave, Free.smoothWave, SchwartzMap.fourierInv_coe]

/-- The same Cauchy solution in the L² realization of the common propagator. -/
theorem comparisonWave_toL2 (f g : SpatialTest n) (t : ℝ) :
    ⇑(Free.wave t ((testSchwartz f).toLp 2) ((testSchwartz g).toLp 2)) =ᵐ[volume]
      fun x => (comparisonWave f g (t, x) : ℂ) := by
  rw [comparisonWave_eq_realWave, ← Free.smoothWave_toLp]
  have hf : Free.complexify (realProfile f) = testSchwartz f := by ext x; rfl
  have hg : Free.complexify (realProfile g) = testSchwartz g := by ext x; rfl
  rw [← hf, ← hg, ← Free.complexify_realWave]
  exact (Free.complexify (Free.realWave t (realProfile f) (realProfile g))).coeFn_toLp 2

/-- The common free-wave theorem gives the angular Fourier convention, even at ζ = 0. -/
theorem comparisonWave_fourier (f g : SpatialTest n) (t : ℝ) (ζ : Space n) :
    Free.angularFourier (fun x => comparisonWave f g (t,x)) ζ =
      Real.cos (t * ‖ζ‖) • Free.angularFourier f ζ +
      (if ζ = 0 then t else Real.sin (t * ‖ζ‖) / ‖ζ‖) • Free.angularFourier g ζ := by
  rw [comparisonWave_eq_realWave]
  exact Free.freeFourier t (realProfile f) (realProfile g) ζ

/-- Lemma 2.A1 as used in the two high-dimensional existence theorems. -/
theorem comparisonWave_cone (hn : 2 ≤ n) (f g : SpatialTest n) (R : ℝ) (hR : 0 < R)
    (hs : tsupport f ∪ tsupport g ⊆ ball (0 : Space n) R)
    (t : ℝ) (ht : 0 ≤ t) (x : Space n) (hx : t + R < ‖x‖) :
    comparisonWave f g (t,x) = 0 := by
  have h := Free.freeCone hn f g f.contDiff f.hasCompactSupport g.contDiff g.hasCompactSupport hR
  rw [comparisonWave_eq_realWave]
  refine h.2.2.2.2 ?_ ?_ t ht x (by rwa [add_comm])
  · exact fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
      (mem_ball_zero_iff.mp (hs (.inl h'))).not_ge hy.le
  · exact fun y hy => image_eq_zero_of_notMem_tsupport fun h' =>
      (mem_ball_zero_iff.mp (hs (.inr h'))).not_ge hy.le

end Strauss.High.Grid
