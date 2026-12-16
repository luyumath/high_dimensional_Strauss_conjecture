module

public import Strauss.High.PatchField
public import Strauss.High.Assembly

/-! Linearity on smooth compact corrections and preservation of the initial data. -/

@[expose] public section
noncomputable section
open Set MeasureTheory

namespace Strauss.High.Grid

open Strauss.Weak PDE.Common
variable {n : ℕ} {ι : Type*} {L R : ℝ}

theorem test_sum (s : Finset ι) (u : ι → SpacetimeTest n) (z : ℝ × Space n) :
    (∑ i ∈ s, u i) z = ∑ i ∈ s, u i z := by
  simp only [FunLike.coe_sum, Finset.sum_apply]

theorem dt_sum (s : Finset ι) (u : ι → SpacetimeTest n) :
    dt (∑ i ∈ s, u i) = ∑ i ∈ s, dt (u i) := by
  unfold dt
  exact map_sum _ _ _

theorem dx_sum (s : Finset ι) (u : ι → SpacetimeTest n) (j : Fin n) :
    dx j (∑ i ∈ s, u i) = ∑ i ∈ s, dx j (u i) := by
  unfold dx
  exact map_sum _ _ _

theorem wave_sum (s : Finset ι) (u : ι → SpacetimeTest n) :
    wave (∑ i ∈ s, u i) = ∑ i ∈ s, wave (u i) := by
  simp only [wave, dt_sum, dx_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := s)]

theorem field_sum (s : Finset ι) (u : ι → SpacetimeTest n) (z : ℝ × Space n) :
    field (∑ i ∈ s, u i) z = ∑ i ∈ s, field (u i) z := by
  apply PiLp.ext
  intro j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  cases j using Fin.cases with
  | zero => simp only [field, timeSpaceCons_zero, dt_sum, test_sum]
  | succ j => simp only [field, timeSpaceCons_succ, dx_sum, test_sum]

theorem test_sum_support {s : Finset ι} {u : ι → SpacetimeTest n} {K : Set (ℝ × Space n)}
    (h : ∀ i ∈ s, tsupport (⇑(u i)) ⊆ K) :
    tsupport (⇑(∑ i ∈ s, u i)) ⊆ K := by
  have hu : IsCompact (⋃ i ∈ s, tsupport (⇑(u i))) :=
    s.finite_toSet.isCompact_biUnion fun i _ => (u i).hasCompactSupport
  refine Set.Subset.trans (closure_minimal ?_ hu.isClosed)
    (iUnion₂_subset fun i hi => h i hi)
  intro z hz
  by_contra hn
  apply hz
  rw [test_sum]
  exact Finset.sum_eq_zero fun i hi =>
    image_eq_zero_of_notMem_tsupport fun hzi => hn (mem_iUnion₂.mpr ⟨i,hi,hzi⟩)

theorem zero_initial {E : ℝ × Space n → ℝ} {u : SpacetimeTest n}
    (hu : tsupport (⇑u) ⊆ positive E) (x : Space n) :
    u (0,x) = 0 ∧ dt u (0,x) = 0 := by
  have hz := patch_vanish u (z := (0,x)) fun h => lt_irrefl (0 : ℝ) (hu h).1
  exact ⟨hz.1,hz.2.2.2⟩

end Strauss.High.Grid
end
