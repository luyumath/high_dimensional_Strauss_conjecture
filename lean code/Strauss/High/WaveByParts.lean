module

public import Strauss.High.TimeByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The wave operator and the two prescribed initial traces on a finite closed slab. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p r t σ θ c C : ℝ} {j : ℕ}
variable {w₀ w E : ℝ × Space n → ℝ}
variable {hp : 1 < p} (s : CorrectionSequence p hp r σ c C w₀)
variable {T : ℝ}
variable {d e : ℝ} {v : ℝ × Space n} {N J : ℕ}
variable {ε D B A : ℝ}
variable {V : ℝ × Space n → ℝ}
variable {u : Weak.SolutionCurve n p (q p hp)}
variable {W U : ℝ × Space n → ℝ}
variable {wseq : ℕ → ℝ × Space n → ℝ}
variable {ψ : SpacetimeTest n} {f g : SpatialTest n}


theorem spatial_slab (hw : ContDiffOn ℝ 2 w (forwardDomain n)) (i : Fin n)
    (ψ : SpacetimeTest n) (T : ℝ) :
    (∫ z, w z * Weak.dx i (Weak.dx i ψ) z ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) =
      ∫ z, forwardD (0,EuclideanSpace.single i 1)
      (forwardD (0,EuclideanSpace.single i 1) w) z * ψ z
        ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n))) := by
  let v : ℝ × Space n := (0, EuclideanSpace.single i 1)
  have hi := slab_test_integrable hw.continuousOn (Weak.dx i (Weak.dx i ψ)) T
  have hi' := slab_test_integrable (forwardD_continuous (forwardD_c1 hw v) v) ψ T
  rw [integral_prod _ hi,integral_prod _ hi']
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono
    (fun t ht => shift_second_partial hw ht.1 i ψ))

theorem cancel_spatial_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} {F G : Fin n → α → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hf : ∀ i, Integrable (F i) μ) (hg : ∀ i, Integrable (G i) μ)
    (he : ∀ i, (∫ x, F i x ∂μ) = ∫ x, G i x ∂μ) :
    (∫ x, (a x - ∑ i, F i x) - (b x - ∑ i, G i x) ∂μ) =
      ∫ x, a x - b x ∂μ := by
  have hF := integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hG := integrable_finsetSum Finset.univ (fun i _ => hg i)
  have h₁ : Integrable (fun x => a x - ∑ i, F i x) μ := ha.sub hF
  have h₂ : Integrable (fun x => b x - ∑ i, G i x) μ := hb.sub hG
  rw [integral_sub h₁ h₂,integral_sub ha hF,integral_sub hb hG,
    integral_finsetSum _ (fun i _ => hf i),integral_finsetSum _ (fun i _ => hg i),
    integral_sub ha hb,Finset.sum_congr rfl (fun i _ => he i),sub_sub_sub_cancel_right]

theorem wave_initial
    (hw : ContDiffOn ℝ 2 w (forwardDomain n))
    (hf : ∀ x, w (0,x) = ε * f x)
    (hg : ∀ x, derivWithin (fun t => w (t,x)) time 0 = ε * g x)
    (hT : 0 < T) (hs : ∀ z ∈ tsupport ψ, z.1 < T) :
    (∫ z, w z * Weak.wave ψ z - forwardWave w z * ψ z
      ∂((volume.restrict (Icc 0 T)).prod (volume : Measure (Space n)))) = Weak.initialPairing ε f g ψ := by
  have he := cancel_spatial_sum
    (slab_test_integrable hw.continuousOn (Weak.dt (Weak.dt ψ)) T)
    (slab_test_integrable (forwardD_continuous (forwardD_c1 hw (1,0)) (1,0)) ψ T)
    (F := fun i z => w z * Weak.dx i (Weak.dx i ψ) z)
    (G := fun i z => forwardD (0,EuclideanSpace.single i 1)
      (forwardD (0,EuclideanSpace.single i 1) w) z * ψ z)
    (fun i => slab_test_integrable hw.continuousOn (Weak.dx i (Weak.dx i ψ)) T)
    (fun _ => slab_test_integrable (forwardD_continuous (forwardD_c1 hw _) _) ψ T)
    (fun i => spatial_slab hw i ψ T)
  simp only [Weak.wave,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_sum,
    Finset.sum_apply,forwardWave,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
  exact he.trans (integrate_time_twice hw hf hg hT hs)

end Strauss.High.Grid
end
