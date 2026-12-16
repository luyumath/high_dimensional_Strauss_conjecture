module

public import Strauss.Ten.CutLp

/-! Passing the cutoff through a finite word of directional derivatives. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open LineDeriv Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {k : ℕ} {u : 𝓢'(Space n, ℂ)}

/-- All directional derivatives, including order zero, represented in the same Lᵣ. -/
def DerivsLp (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : 𝓢'(Space n, ℂ)) : Prop :=
  ∀ (j : ℕ) (m : Fin j → Space n), ∃ g : SpatialLp n r, ∂^{m} u = (g : 𝓢'(Space n, ℂ))

theorem lowSum_derivsLp (ht : r ≠ ⊤) (N : ℕ) (v : SpatialLp n r) :
    DerivsLp r (lowSum ht N v : 𝓢'(Space n, ℂ)) :=
  fun _ m ↦ lowSum_derivatives ht le_rfl N v m

theorem DerivsLp.deriv (hu : DerivsLp r u) (w : Space n) : DerivsLp r (∂_{w} u) := by
  intro j m
  have h := hu (j+1) (Fin.snoc m w)
  rw [iteratedLineDerivOp_succ_right, Fin.init_snoc, Fin.snoc_last] at h
  exact h

/-- At level zero the cutoff tends to one. Once differentiated the factor tends to zero. -/
theorem cutDistrib_limit (ht : r ≠ ⊤) (hu : DerivsLp r u) (m : Fin k → Space n)
    (l : ℕ) (ψ : 𝓢(Space n, ℂ)) (hψ : l = 0 → ψ = zeta) :
    ∃ (g : SpatialLp n r) (f : ℕ → SpatialLp n r), ∂^{m} u = (g : 𝓢'(Space n, ℂ)) ∧
      (∀ R, ∂^{m} (cutDistrib R l ψ u) = (f R : 𝓢'(Space n, ℂ))) ∧
      Tendsto f atTop (𝓝 (if l = 0 then g else 0)) := by
  induction k generalizing u l ψ with
  | zero =>
    obtain ⟨g,hg⟩ := hu 0 m
    rw [iteratedLineDerivOp_fin_zero] at hg
    refine ⟨g,fun R ↦ cutLp R l ψ g,hg,fun R ↦ ?_,?_⟩
    · rw [iteratedLineDerivOp_fin_zero, hg, cutDistrib_lp]
    · split
      · rename_i hl
        rw [hψ hl, hl]
        exact tendsto_cutLp_zero ht g
      · exact tendsto_cutLp_pos (by assumption) ψ g
  | succ k ih =>
    let w := m (Fin.last k)
    obtain ⟨a,f,_,hf,hf'⟩ := ih hu (Fin.init m) (l+1) (∂_{w} ψ) (by simp)
    obtain ⟨b,g,hb,hg,hg'⟩ := ih (hu.deriv w) (Fin.init m) l ψ hψ
    refine ⟨b,fun R ↦ f R + g R,?_,fun R ↦ ?_,?_⟩
    · rw [iteratedLineDerivOp_succ_right]
      exact hb
    · rw [iteratedLineDerivOp_succ_right, cutDistrib_deriv, iteratedLineDerivOp_add,
        Lp.toTemperedDistribution_add, hf, hg]
    · simpa only [Nat.succ_ne_zero, ite_false, zero_add] using hf'.add hg'

theorem cutDistrib_error (ht : r ≠ ⊤) (hu : DerivsLp r u) (m : Fin k → Space n) :
    ∃ g : ℕ → SpatialLp n r, (∀ R, ∂^{m} (u - cutDistrib R 0 zeta u) =
      (g R : 𝓢'(Space n, ℂ))) ∧ Tendsto g atTop (𝓝 0) := by
  obtain ⟨a,f,ha,hf,hf'⟩ := cutDistrib_limit ht hu m 0 zeta (fun _ ↦ rfl)
  refine ⟨fun R ↦ a - f R,fun R ↦ ?_,?_⟩
  · rw [sub_eq_add_neg, iteratedLineDerivOp_add, iteratedLineDerivOp_neg, ha, hf,
      Lp.toTemperedDistribution_sub, sub_eq_add_neg]
  · simpa only [ite_true, sub_self] using (tendsto_const_nhds (x := a)).sub hf'

end Strauss.Ten
