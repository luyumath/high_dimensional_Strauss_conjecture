module

public import Strauss.Weak.Basic
import Strauss.Weak.Integrability
import PDE.DistributionTheory.TestFunction.Derivative.Commutation
public import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-! Section 1.5. Derivatives of the tests and the boundary sign in (1.3). -/

public section

open MeasureTheory Set

namespace Strauss
namespace Weak

variable {n : ℕ}

theorem dt_apply (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    dt ψ (t, x) = fderiv ℝ ψ (t, x) (1, 0) := by
  exact TestFunction.lineDerivCLM_apply_eq_fderiv _ ψ _

theorem hasDerivAt_time (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    HasDerivAt (fun s => ψ (s, x)) (dt ψ (t, x)) t := by
  rw [dt_apply]
  exact ((ψ.contDiff.differentiable (by simp)) (t, x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const (x := t) (c := x)))

theorem dt_dt_apply (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    dt (dt ψ) (t, x) = deriv (deriv (fun s => ψ (s, x))) t :=
  have hd : deriv (fun s => ψ (s, x)) = fun s => dt ψ (s, x) :=
    funext fun s => (hasDerivAt_time ψ s x).deriv
  (hasDerivAt_time (dt ψ) t x).deriv.symm.trans (congrArg (fun f => deriv f t) hd.symm)

theorem dx_apply (i : Fin n) (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    dx i ψ (t, x) = fderiv ℝ (fun y => ψ (t, y)) x (EuclideanSpace.single i 1) :=
  have h := ((ψ.contDiff.differentiable (by simp)) (t, x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := t)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x))
  by
    rw [dx, TestFunction.lineDerivCLM_apply_eq_fderiv]
    simpa [Function.comp_def] using
      congrArg (fun L : Space n →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) h.fderiv.symm

theorem spatialDeriv_apply (i : Fin n) (φ : SpatialTest n) (x : Space n) :
    spatialDeriv i φ x = fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  exact TestFunction.lineDerivCLM_apply_eq_fderiv _ φ _

theorem wave_apply (ψ : SpacetimeTest n) (t : ℝ) (x : Space n) :
    wave ψ (t, x) = deriv (deriv (fun s => ψ (s, x))) t -
      ∑ i : Fin n, dx i (dx i ψ) (t, x) := by
  simp only [wave, FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sum, Finset.sum_apply, dt_dt_apply]

/-- A single positive upper endpoint works for all spatial sections. -/
theorem exists_time_above_support (ψ : SpacetimeTest n) :
    ∃ T : ℝ, 0 < T ∧ ∀ z ∈ tsupport ψ, z.1 < T :=
  let ⟨R, hR, hsub⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall_lt 0 0
  ⟨R + 1, add_pos hR zero_lt_one, fun z hz =>
    ((le_abs_self z.1).trans ((norm_fst_le z).trans (mem_closedBall_zero_iff.mp (hsub hz)))).trans_lt
      (lt_add_one R)⟩

theorem vanish_above_support {ψ : SpacetimeTest n} {T : ℝ}
    (h : ∀ z ∈ tsupport ψ, z.1 < T) (x : Space n) :
    ψ (T, x) = 0 ∧ dt ψ (T, x) = 0 :=
  have hz : (T, x) ∉ tsupport ψ := fun hz => lt_irrefl T (h _ hz)
  ⟨image_eq_zero_of_notMem_tsupport hz, by rw [dt_apply, fderiv_of_notMem_tsupport ℝ hz]; rfl⟩

/-- Product rule for the two time integrations by parts. -/
theorem boundary_derivative (ψ : SpacetimeTest n) (x : Space n)
    {w w₁ : ℝ → ℝ} {w₂ t : ℝ} (hw : HasDerivAt w (w₁ t) t) (hw₁ : HasDerivAt w₁ w₂ t) :
    HasDerivAt (fun s => w s * dt ψ (s, x) - w₁ s * ψ (s, x))
      (w t * dt (dt ψ) (t, x) - w₂ * ψ (t, x)) t := by
  have hd := (hw.mul (hasDerivAt_time (dt ψ) t x)).sub (hw₁.mul (hasDerivAt_time ψ t x))
  convert hd using 1
  ring

/-- The time boundary in (1.3). The derivatives at the endpoints are one-sided. -/
theorem time_boundary {ψ : SpacetimeTest n} (x : Space n) {T : ℝ}
    (hT : 0 < T) (hs : ∀ z ∈ tsupport ψ, z.1 < T)
    {w w₁ w₂ : ℝ → ℝ}
    (h₀ : ∀ t ∈ Icc 0 T, HasDerivWithinAt w (w₁ t) (Icc 0 T) t)
    (h₁ : ∀ t ∈ Icc 0 T, HasDerivWithinAt w₁ (w₂ t) (Icc 0 T) t)
    (h₂ : ContinuousOn w₂ (Icc 0 T)) :
    (∫ t in (0 : ℝ)..T, w t * dt (dt ψ) (t, x) - w₂ t * ψ (t, x)) =
      w₁ 0 * ψ (0, x) - w 0 * dt ψ (0, x) :=
  have hc : ContinuousOn w (Icc 0 T) := fun t ht => (h₀ t ht).continuousWithinAt
  have hc₁ : ContinuousOn w₁ (Icc 0 T) := fun t ht => (h₁ t ht).continuousWithinAt
  have hψ (φ : SpacetimeTest n) : ContinuousOn (fun t => φ (t, x)) (Icc 0 T) :=
    (φ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hcont := (hc.mul (hψ (dt ψ))).sub (hc₁.mul (hψ ψ))
  have hint := ((hc.mul (hψ (dt (dt ψ)))).sub (h₂.mul (hψ ψ))).intervalIntegrable_of_Icc
    (μ := volume) hT.le
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :=
    boundary_derivative ψ x
      ((h₀ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      ((h₁ t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont hd hint
  have hz := vanish_above_support hs x
  by simpa only [Pi.sub_apply, Pi.mul_apply, hz.1, hz.2, mul_zero, sub_zero, zero_sub,
    neg_sub] using hi

/-- Substitution of both prescribed initial data. The outer integral is finite. -/
theorem time_boundary_initial {ψ : SpacetimeTest n} {T : ℝ} (hT : 0 < T)
    (hs : ∀ z ∈ tsupport ψ, z.1 < T)
    {w w₁ w₂ : ℝ × Space n → ℝ} {ε : ℝ} {f g : SpatialTest n}
    (h₀ : ∀ x t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => w (s, x)) (w₁ (t, x)) (Icc 0 T) t)
    (h₁ : ∀ x t, t ∈ Icc 0 T →
      HasDerivWithinAt (fun s => w₁ (s, x)) (w₂ (t, x)) (Icc 0 T) t)
    (h₂ : ∀ x, ContinuousOn (fun t => w₂ (t, x)) (Icc 0 T))
    (hf : ∀ x, w (0, x) = ε * f x) (hg : ∀ x, w₁ (0, x) = ε * g x) :
    let F := fun x => ∫ t in (0 : ℝ)..T,
      w (t, x) * dt (dt ψ) (t, x) - w₂ (t, x) * ψ (t, x)
    Integrable F volume ∧ (∫ x, F x) = initialPairing ε f g ψ := by
  intro F
  have he : F = fun x => ε * (g x * ψ (0, x) - f x * dt ψ (0, x)) := by
    funext x
    exact (time_boundary x hT hs (h₀ x) (h₁ x) (h₂ x)).trans
      (by rw [hg, hf, mul_sub, mul_assoc, mul_assoc])
  rw [he]
  exact ⟨(integrable_initial f g ψ).const_mul ε, integral_const_mul _ _⟩

end Weak

end Strauss
end
