module

public import Strauss.Ten.DiffCube

/-! Fourth difference on Lᵣ classes, with the crude bound for every step. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def diffLp (r : ℝ≥0∞) [Fact (1 ≤ r)] (k : ℕ) (y : V) :
    Lp ℂ r (volume : Measure V) →L[ℂ] Lp ℂ r (volume : Measure V) :=
  ((Lp.compMeasurePreservingₗᵢ ℂ (· + y) (measurePreserving_add_right volume y)).toContinuousLinearMap
    - ContinuousLinearMap.id ℂ _) ^ k

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem diffLp_succ (k : ℕ) (y : V) (f : Lp ℂ r (volume : Measure V)) :
    diffLp r (k+1) y f =
      (Lp.compMeasurePreservingₗᵢ ℂ (· + y) (measurePreserving_add_right volume y))
        (diffLp r k y f) - diffLp r k y f := by
  rw [diffLp, pow_succ', mul_apply_eq_comp]
  rfl

theorem diffLp_ae (k : ℕ) (y : V) (f : Lp ℂ r (volume : Measure V)) :
    diffLp r k y f =ᵐ[volume] Rd.higherDiff k y f := by
  induction k with
  | zero =>
    rw [diffLp, pow_zero, one_apply_eq_self]
    exact EventuallyEq.rfl
  | succ k ih =>
    rw [diffLp_succ, Rd.higherDiff_def, Function.iterate_succ_apply', Rd.fwdDiff_eq_sub]
    refine (Lp.coeFn_sub _ _).trans (EventuallyEq.sub ?_ ih)
    refine (Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right volume y)).trans ?_
    exact Rd.ae_comp_add_right ih y

theorem diffLp_ae_of_eq {f : Lp ℂ r (volume : Measure V)} {g : V → ℂ} (h : f =ᵐ[volume] g)
    (k : ℕ) (y : V) : diffLp r k y f =ᵐ[volume] Rd.higherDiff k y g :=
  (diffLp_ae k y f).trans (Rd.higherDiff_congr_ae h k y)

theorem eNorm_diffLp {f : Lp ℂ r (volume : Measure V)} {g : V → ℂ} (h : f =ᵐ[volume] g)
    (k : ℕ) (y : V) : ‖diffLp r k y f‖ₑ = eLpNorm (Rd.higherDiff k y g) r volume := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae (diffLp_ae_of_eq h k y)]

theorem eNorm_diffLp_crude (k : ℕ) (y : V) (f : Lp ℂ r (volume : Measure V)) :
    ‖diffLp r k y f‖ₑ ≤ 2 ^ k * ‖f‖ₑ := by
  rw [eNorm_diffLp (f := f) EventuallyEq.rfl, Lp.eNorm_def]
  exact Rd.eLpNorm_higherDiff_le_two_pow_mul (Lp.aestronglyMeasurable f) Fact.out k y

theorem eNorm_diffLp_smooth (ht : r ≠ ⊤) (h : ℝ) (e : V) (k : ℕ) (G : 𝓢(V, ℂ)) :
    ‖diffLp r k (h • e) (G.toLp r)‖ₑ ≤
      ‖h‖ₑ ^ k * ‖(∂^{fun _ : Fin k ↦ e} G).toLp r‖ₑ := by
  rw [eNorm_diffLp (G.coeFn_toLp r volume), Lp.eNorm_def,
    eLpNorm_congr_ae ((∂^{fun _ : Fin k ↦ e} G).coeFn_toLp r volume)]
  exact eLpNorm_higher_schwartz ht h e k G

theorem eNorm_diffLp_tsum (ht : r ≠ ⊤) (k : ℕ) (y : Space n) (f : SpatialLp n r) :
    ‖diffLp r k y f‖ₑ ≤ ∑' j, ‖diffLp r k y (blockLp ht j f)‖ₑ := by
  have h := ((diffLp r k y).continuous.tendsto f).comp (tendsto_sum_blockLp ht f)
  refine le_of_tendsto h.eNorm (Eventually.of_forall fun J ↦ ?_)
  simp only [Function.comp_apply, map_sum]
  exact (eNorm_sum_le _ _).trans (sum_le_tsum _)

end Strauss.Ten
