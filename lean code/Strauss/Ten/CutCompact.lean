module

public import Strauss.Ten.CutDeriv
public import Strauss.Ten.LowReal

/-! Spatial cutoff of a common smooth representative and convergence of its biharmonic error. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open LineDeriv Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {k : ℕ} {f : Space n → ℂ}

def compactApprox (R : ℕ) (hf : ContDiff ℝ ∞ f) : 𝓢(Space n, ℂ) :=
  ((cutJet_compact R).mul_right (f' := f)).toSchwartzMap
    ((cutJet_temperate R 0 zeta).1.mul hf)

theorem compactApprox_apply (R : ℕ) (hf : ContDiff ℝ ∞ f) (x : Space n) :
    compactApprox R hf x = cutJet R 0 zeta x * f x := rfl

theorem compactApprox_support (R : ℕ) (hf : ContDiff ℝ ∞ f) :
    HasCompactSupport (⇑(compactApprox R hf)) :=
  (cutJet_compact R).mul_right (f' := f)

theorem compactApprox_real (R : ℕ) (hf : ContDiff ℝ ∞ f) (hr : RealValued f) :
    RealValued (⇑(compactApprox R hf)) := by
  intro x
  rw [compactApprox_apply, cutJet, pow_zero, one_smul, Complex.mul_im, hr, zeta_real]
  ring

omit [Fact (1 ≤ r)] in
theorem compactApprox_lp (R : ℕ) (hf : ContDiff ℝ ∞ f) {g : SpatialLp n r}
    (hg : g =ᵐ[volume] f) : (compactApprox R hf).toLp r = cutLp R 0 zeta g := by
  apply Lp.ext
  filter_upwards [(compactApprox R hf).coeFn_toLp r, cutLp_ae R 0 zeta g, hg] with x hx hy hz
  rw [hx, hy, hz, compactApprox_apply]

/-- In particular this gives convergence in W^{4,r} for every admissible r, with the same cutoff. -/
theorem compactApprox_error (ht : r ≠ ⊤) (hf : ContDiff ℝ ∞ f) {g : SpatialLp n r}
    (hg : g =ᵐ[volume] f) (hu : DerivsLp r (g : 𝓢'(Space n, ℂ))) (m : Fin k → Space n) :
    ∃ a : ℕ → SpatialLp n r, (∀ R, ∂^{m} ((g - (compactApprox R hf).toLp r volume :
      SpatialLp n r) : 𝓢'(Space n, ℂ)) = (a R : 𝓢'(Space n, ℂ))) ∧ Tendsto a atTop (𝓝 0) := by
  obtain ⟨a,ha,ha'⟩ := cutDistrib_error ht hu m
  refine ⟨a,fun R ↦ ?_,ha'⟩
  rw [compactApprox_lp _ hf hg, Lp.toTemperedDistribution_sub, ← cutDistrib_lp, ha]

theorem compactApprox_laplacian_sq (ht : r ≠ ⊤) (hf : ContDiff ℝ ∞ f) {g : SpatialLp n r}
    (hg : g =ᵐ[volume] f) (hu : DerivsLp r (g : 𝓢'(Space n, ℂ))) :
    ∃ a : ℕ → SpatialLp n r, (∀ R, Δ (Δ ((g - (compactApprox R hf).toLp r volume :
      SpatialLp n r) : 𝓢'(Space n, ℂ))) = (a R : 𝓢'(Space n, ℂ))) ∧
      Tendsto a atTop (𝓝 0) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  choose a ha ha' using fun i j : Fin n ↦
    compactApprox_error ht hf hg hu (![b i, b i, b j, b j] : Fin 4 → Space n)
  refine ⟨fun R ↦ ∑ i, ∑ j, a i j R,fun R ↦ ?_,?_⟩
  · rw [TemperedDistribution.laplacian_eq_sum b, TemperedDistribution.laplacian_eq_sum b,
      Lp.toTemperedDistribution_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lineDerivOp_sum, lineDerivOp_sum, Lp.toTemperedDistribution_sum]
    exact Finset.sum_congr rfl fun j _ ↦ ha i j R
  · have h (i : Fin n) : Tendsto (fun R ↦ ∑ j, a i j R) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ (fun j _ ↦ ha' i j))
    simpa using (tendsto_finsetSum Finset.univ (fun i _ ↦ h i))

end Strauss.Ten
