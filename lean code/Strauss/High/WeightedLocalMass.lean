module

public import Strauss.High.WeightedPositivePatch
public import Strauss.High.LocalMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local lower estimate for the same family of weighted patches. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}

theorem weighted_power_on {I : Finset (Index n)} {B : Set (Space n)}
    (hp : 1 < p) {W : Space n → ℝ} (hW : ∀ x, W x ∈ Ioc (0:ℝ) 1) (a : Index n → Space n → ℝ)
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hi : ∀ i ∈ s, Integrable (fun x => W x * a i x ^ p))
    (hfull : Integrable (fun x => W x * (∑ i ∈ s, a i x) ^ p))
    (hI : I ⊆ s) (hsupp : ∀ i ∈ I, ∀ x ∉ B, a i x = 0) :
    ∑ i ∈ I, (∫ x, W x * a i x ^ p) ≤ ∫ x in B, W x * (∑ i ∈ s, a i x) ^ p := by
  have h : ∀ i ∈ I, IntegrableOn (fun x => W x * a i x ^ p) B volume :=
    fun i j => (hi i (hI j)).integrableOn
  calc
    _ = ∑ i ∈ I, ∫ x in B, W x * a i x ^ p :=
      Finset.sum_congr rfl fun i j => (setIntegral_eq_integral_of_forall_compl_eq_zero
        (f := fun x => W x * a i x ^ p) fun x hx => by
          rw [hsupp i j x hx, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero]).symm
    _ = ∫ x in B, ∑ i ∈ I, W x * a i x ^ p := (integral_finsetSum I h).symm
    _ ≤ _ := integral_mono (integrable_finsetSum I h) hfull.integrableOn
      (fun x => by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (subfamily_power hI (fun i => a i x)
          hp fun i j => ha i j x) (hW x).1.le)

set_option maxHeartbeats 500000 in
/-- Every D,B is tested with the same family and radius. No disjointness of core intervals. -/
theorem weighted_local_mass {F : Set (ℝ × Space n)} {t : ℝ} {f : Space n → ℝ} {ξ : Index n → ℝ}
    (hp : 1 < p) {W : Space n → ℝ} (hW : ∀ x, W x ∈ Ioc (0:ℝ) 1) (hc : 0 ≤ c) (hL : 0 < L) (hr : 0 < R)
    (hs : (s : Set (Index n)) = selected F L R)
    (hf : Integrable f) (hn : ∀ x, 0 ≤ f x)
    (hosc : ∀ i ∈ s, t ∈ closedOuter L i.1 → ∀ x ∈ closedCube R i.2,
      ξ i ≤ f x ∧ f x ≤ 2 * ξ i)
    (a : Index n → Space n → ℝ)
    (ha : ∀ i ∈ s, ∀ x, 0 ≤ a i x)
    (hi : ∀ i ∈ s, Integrable (fun x => W x * a i x ^ p))
    (hfull : Integrable (fun x => W x * (∑ i ∈ s, a i x) ^ p))
    (hu : Integrable (fun x => (∑ i ∈ s, a i x) ^ p))
    (hsupp : ∀ i ∈ s, ∀ x ∉ cube R i.2, a i x = 0)
    (hlow : ∀ i ∈ s, t ∈ core L i.1 → c * mass R ξ i ≤ ∫ x, W x * a i x ^ p)
    (D B : Set (Space n)) (hD : ∀ x ∈ closure D, (t,x) ∈ F)
    (hgap : 2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ)) :
    c/2 * (∫ x in D, f x) ≤ ∫ x in B, (∑ i ∈ s, a i x) ^ p := by
  let I := s.filter (fun i => t ∈ core L i.1 ∧ (D ∩ closedCube R i.2).Nonempty)
  have sub : I ⊆ s := Finset.filter_subset _ _
  have cov (x) (hx : x ∈ D) : ∃ i ∈ I, x ∈ closedCube R i.2 := by
    obtain ⟨i,hi',ht,hx'⟩ := covers hL hr (hD x (subset_closure hx))
    have hsi : i ∈ (s : Set (Index n)) := hs.symm ▸ hi'
    exact ⟨i,Finset.mem_filter.mpr ⟨hsi,ht,x,hx,hx'⟩,hx'⟩
  have ht (i) (j : i ∈ I) := (Finset.mem_filter.mp j).2.1
  have hm := cover_mass (ξ := ξ) hf hn cov fun i j =>
    hosc i (sub j) (outer_closed _ _ (core_outer hL (ht i j)))
  have inside (i) (j : i ∈ I) := cube_inside hr hgap (Finset.mem_filter.mp j).2.2
  calc
    _ ≤ c/2 * (2 * ∑ i ∈ I, mass R ξ i) :=
      mul_le_mul_of_nonneg_left hm (div_nonneg hc (by norm_num))
    _ = ∑ i ∈ I, c * mass R ξ i := by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ i ∈ I, ∫ x, W x * a i x ^ p := Finset.sum_le_sum fun i j => hlow i (sub j) (ht i j)
    _ ≤ ∫ x in B, W x * (∑ i ∈ s, a i x) ^ p := weighted_power_on hp hW a ha hi hfull sub fun i j x hx => hsupp i (sub j) x
      (fun h => hx (inside i j (cube_subset _ _ h)))
    _ ≤ _ := integral_mono hfull.integrableOn hu.integrableOn fun x =>
      mul_le_of_le_one_left (Real.rpow_nonneg
        (Finset.sum_nonneg (fun i hi' => ha i hi' x)) _) (hW x).2

end Strauss.High.Grid
end
