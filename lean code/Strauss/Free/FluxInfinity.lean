module

public import Strauss.Free.Boundary

/-! Disappearance of the outer flux at infinity by Schwartz decay, Lemma 2.A1 (2). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open PDE.Analysis Metric Filter Topology

namespace Strauss.Free
variable {n : ℕ}

theorem integrable_product (u w : 𝓢(Space n, ℝ)) : Integrable (fun x ↦ u x * w x) :=
  (u.memLp 2 volume).integrable_mul (w.memLp 2 volume)

theorem integrable_square (u : 𝓢(Space n, ℝ)) : Integrable (fun x ↦ u x ^ 2) := by
  simpa only [sq] using integrable_product u u

theorem integrable_density (u w : 𝓢(Space n, ℝ)) : Integrable (density u w) := by
  exact ((integrable_square w).add
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_square (coord i u))).const_mul (1 / 2)

theorem integrable_flux_deriv (u w : 𝓢(Space n, ℝ)) (i : Fin n) :
    Integrable (PDE.partialDeriv i (flux u w i)) := by
  have he := PDE.partialDeriv_mul_of_contDiff i (w.smooth 1) ((coord i u).smooth 1)
  change Integrable (fun x ↦ PDE.partialDeriv i (fun y ↦ w y * coord i u y) x)
  rw [he]
  simp_rw [← coord_apply]
  exact (integrable_product (coord i w) (coord i u)).add
    (integrable_product w (coord i (coord i u)))

theorem integrable_fluxDiv (u w : 𝓢(Space n, ℝ)) : Integrable (fluxDiv u w) :=
  integrable_finsetSum Finset.univ fun i _ ↦ integrable_flux_deriv u w i

/-- No boundary term in the whole-space integration by parts, for each component. -/
theorem integral_flux_deriv (u w : 𝓢(Space n, ℝ)) (i : Fin n) :
    (∫ x, PDE.partialDeriv i (flux u w i) x) = 0 := by
  have he := PDE.partialDeriv_mul_of_contDiff i (w.smooth 1) ((coord i u).smooth 1)
  unfold flux
  rw [he]
  simp_rw [← coord_apply]
  rw [integral_add (integrable_product (coord i w) (coord i u))
    (integrable_product w (coord i (coord i u)))]
  have hi : (∫ x, w x * coord i (coord i u) x) = -∫ x, coord i w x * coord i u x :=
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left w (coord i u)
      (EuclideanSpace.single i (1 : ℝ))
  rw [hi, add_neg_cancel]

theorem integral_fluxDiv (u w : 𝓢(Space n, ℝ)) : (∫ x, fluxDiv u w x) = 0 := by
  unfold fluxDiv
  rw [integral_finsetSum _ (fun i _ ↦ integrable_flux_deriv u w i)]
  exact Finset.sum_eq_zero fun i _ ↦ integral_flux_deriv u w i

/-- Flux through a large sphere, with no prior support hypothesis on the solution. -/
theorem tendsto_outer_flux [Fact (0 < n)] (u w : 𝓢(Space n, ℝ)) :
    Tendsto (fun r : ℝ ↦ sphereIntegral n (fun x ↦ w x * radial u x) 0 r)
      atTop (𝓝 0) := by
  have hmono : Monotone (fun r : ℝ ↦ ball (0 : Space n) r) :=
    fun _ _ h ↦ ball_subset_ball h
  have hu : (⋃ r : ℝ, ball (0 : Space n) r) = Set.univ := by
    refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ⟨‖x‖ + 1, ?_⟩
    rw [mem_ball, dist_zero_right]
    exact lt_add_one _
  have ht := tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_ball) hmono
    (integrable_fluxDiv u w).integrableOn
  rw [hu, Measure.restrict_univ, integral_fluxDiv] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact gauss u w hr

end Strauss.Free
