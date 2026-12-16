module

public import Strauss.Ten.RadiusBounds
public import Mathlib.Analysis.Calculus.Taylor

/-! Lemma 5.A5(3). A first nonzero Taylor coefficient isolates a zero without analyticity. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Set Topology

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {w : ℝ → ℝ} {m k : ℕ} {x : ℝ}

def nonflatZeros (m : ℕ) (w : ℝ → ℝ) : Set ℝ :=
  {x | w x = 0 ∧ ∃ j ∈ Finset.Icc 1 m, 0 < jetSize w x j}

theorem first_nonzero_jet (hx : x ∈ nonflatZeros m w) :
    ∃ k ∈ Finset.Icc 1 m, jetCoeff w x k ≠ 0 ∧ ∀ i < k, jetCoeff w x i = 0 := by
  obtain ⟨hz,j,hj,hp⟩ := hx
  have hex : ∃ i, jetCoeff w x i ≠ 0 := ⟨j, abs_pos.mp hp⟩
  have hk := Nat.find_spec hex
  have hk₁ : Nat.find hex ≠ 0 := by
    intro he
    rw [he] at hk
    exact hk (by simp [jetCoeff, hz])
  refine ⟨Nat.find hex, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk₁,
    (Nat.find_min' hex (abs_pos.mp hp)).trans (Finset.mem_Icc.mp hj).2⟩, hk, ?_⟩
  exact fun i hi ↦ not_not.mp (Nat.find_min hex hi)

theorem taylorWithinEval_jet (k : ℕ) (w : ℝ → ℝ) (x y : ℝ) :
    taylorWithinEval w k univ x y = taylorAt k w x (y-x) := by
  rw [taylor_within_apply, taylorAt_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDerivWithin_univ, smul_eq_mul, jetCoeff]
  ring

theorem first_jet_expansion (hw : ContDiff ℝ ∞ w)
    (hl : ∀ i < k, jetCoeff w x i = 0) :
    (fun y ↦ w y - jetCoeff w x k * (y-x)^k) =o[𝓝 x] fun y ↦ (y-x)^k := by
  have he : ∀ y, taylorWithinEval w k univ x y = jetCoeff w x k * (y-x)^k := by
    intro y
    rw [taylorWithinEval_jet, taylorAt_sum, Finset.sum_range_succ]
    rw [Finset.sum_eq_zero (fun i hi ↦ by rw [hl i (Finset.mem_range.mp hi), zero_mul]),
      zero_add]
  simp_rw [← he]
  exact taylor_isLittleO_univ (hw.of_le (by simp))

theorem nonflat_zero_isolated (hw : ContDiff ℝ ∞ w) (hx : x ∈ nonflatZeros m w) :
    ∀ᶠ y in 𝓝[≠] x, w y ≠ 0 := by
  obtain ⟨k,_,hk,hl⟩ := first_nonzero_jet hx
  have hp := abs_pos.mpr hk
  have hb := (first_jet_expansion hw hl).def (half_pos hp)
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with y hy hne
  intro hz
  have hyp : 0 < |(y-x)^k| := abs_pos.mpr (pow_ne_zero k (sub_ne_zero.mpr hne))
  rw [hz, zero_sub, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hy
  exact (not_lt_of_ge hy) (mul_lt_mul_of_pos_right (half_lt_self hp) hyp)

theorem nonflatZeros_countable (m : ℕ) (hw : ContDiff ℝ ∞ w) :
    (nonflatZeros m w).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine isDiscrete_iff_nhdsNE.mpr fun x hx ↦ inf_principal_eq_bot.mpr ?_
  exact (nonflat_zero_isolated hw hx).mono fun _ hy h ↦ hy h.1

theorem nonflatZeros_null (m : ℕ) (hw : ContDiff ℝ ∞ w) :
    volume (nonflatZeros m w) = 0 :=
  (nonflatZeros_countable m hw).measure_zero volume

theorem ae_flat_or_nonzero (m : ℕ) (hw : ContDiff ℝ ∞ w) :
    ∀ᵐ x ∂volume, (∀ j ∈ Finset.Icc 1 m, jetSize w x j = 0) ∨
      (0 < |w x| ∧ ∃ j ∈ Finset.Icc 1 m, 0 < jetSize w x j) := by
  filter_upwards [(nonflatZeros_countable m hw).ae_notMem volume] with x hx
  by_cases he : ∃ j ∈ Finset.Icc 1 m, 0 < jetSize w x j
  · exact Or.inr ⟨abs_pos.mpr fun h ↦ hx ⟨h,he⟩,he⟩
  · exact Or.inl fun j hj ↦ le_antisymm (not_lt.mp fun h ↦ he ⟨j,hj,h⟩) (jetSize_nonneg _ _ _)

end Strauss.Ten
