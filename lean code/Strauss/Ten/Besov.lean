module

public import Strauss.Ten.Sequence

/-! The inhomogeneous Besov condition on tempered distributions, and the exact positive-order embedding. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

abbrev SpatialLp (n : ℕ) (r : ℝ≥0∞) := Lp ℂ r (volume : Measure (Space n))

variable {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ}

def weightedFamily (σ : ℝ) (g : ℕ → SpatialLp n r) (j : ℕ) : SpatialLp n r :=
  (dyadic σ j : ℂ) • g j

theorem norm_weightedFamily (σ : ℝ) (g : ℕ → SpatialLp n r) (j : ℕ) :
    ‖weightedFamily σ g j‖ = dyadic σ j * ‖g j‖ := by
  rw [weightedFamily, norm_smul, Complex.norm_real, Real.norm_of_nonneg (dyadic_pos _ _).le]

/-- Each block is required to be represented by an Lʳ function. No a priori Lʳ
representative of the original tempered distribution is required. -/
def MemBesov (σ : ℝ) (r : ℝ≥0∞) [Fact (1 ≤ r)] (u : 𝓢'(Space n, ℂ)) : Prop :=
  ∃ g : ℕ → SpatialLp n r, (∀ j, distribBlock j u = (g j : 𝓢'(Space n, ℂ))) ∧
    Memℓp (weightedFamily σ g) 2

theorem memBesov_iff_of_blocks {u : 𝓢'(Space n, ℂ)} {g : ℕ → SpatialLp n r}
    (hg : ∀ j, distribBlock j u = (g j : 𝓢'(Space n, ℂ))) :
    MemBesov σ r u ↔ Memℓp (weightedFamily σ g) 2 := by
  refine ⟨?_, fun h ↦ ⟨g, hg, h⟩⟩
  rintro ⟨k, hk, h⟩
  have he : k = g := funext fun j ↦
    Rd.eq_of_toTemperedDistribution_eq ((hk j).symm.trans (hg j))
  exact he ▸ h

/-- The weighted block sum, with the same square as in §5.1. -/
def eBlockSum (σ : ℝ) (g : ℕ → SpatialLp n r) : ℝ≥0∞ :=
  ∑' j, ENNReal.ofReal (dyadic σ j ^ 2) * ‖g j‖ₑ ^ 2

theorem eBlockSum_eq (σ : ℝ) (g : ℕ → SpatialLp n r) :
    eBlockSum σ g = ∑' j, ENNReal.ofReal (‖weightedFamily σ g j‖ ^ 2) := by
  refine tsum_congr fun j ↦ ?_
  rw [norm_weightedFamily, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem mem_weightedFamily_iff (σ : ℝ) (g : ℕ → SpatialLp n r) :
    Memℓp (weightedFamily σ g) 2 ↔ eBlockSum σ g < ⊤ := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), eBlockSum_eq]
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two]
  refine ⟨fun h ↦ h.tsum_ofReal_lt_top, fun h ↦ ?_⟩
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal h.ne

theorem eBlockSum_of_mem {g : ℕ → SpatialLp n r} (hg : Memℓp (weightedFamily σ g) 2) :
    eBlockSum σ g = ENNReal.ofReal (‖(⟨weightedFamily σ g, hg⟩ : SquareFamily (SpatialLp n r))‖ ^ 2) := by
  let v : SquareFamily (SpatialLp n r) := ⟨_, hg⟩
  have h : HasSum (fun j ↦ ‖weightedFamily σ g j‖ ^ 2) (‖v‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) v)
  rw [eBlockSum_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) h.summable, h.tsum_eq]

theorem unweight_weightedFamily {g : ℕ → SpatialLp n r} (h : Memℓp (weightedFamily σ g) 2) :
    unweight σ (⟨_, h⟩ : SquareFamily (SpatialLp n r)) = g := by
  funext j
  change (dyadic (-σ) j : ℂ) • ((dyadic σ j : ℂ) • g j) = _
  rw [dyadic_neg, Complex.ofReal_inv, inv_smul_smul₀ (Complex.ofReal_ne_zero.2
    (dyadic_pos _ _).ne')]

theorem sum_norm_blocks_le (hs : 0 < σ) {g : ℕ → SpatialLp n r}
    (h : Memℓp (weightedFamily σ g) 2) :
    Summable (fun j ↦ ‖g j‖) ∧ ∑' j, ‖g j‖ ≤
      embedConst σ * ‖(⟨_, h⟩ : SquareFamily (SpatialLp n r))‖ := by
  have hu := summable_norm_unweight_le hs (⟨_, h⟩ : SquareFamily (SpatialLp n r))
  rw [unweight_weightedFamily h] at hu
  exact hu

theorem MemBesov.exists_lp (hs : 0 < σ) {u : 𝓢'(Space n, ℂ)} (hu : MemBesov σ r u) :
    ∃ f : SpatialLp n r, u = (f : 𝓢'(Space n, ℂ)) := by
  obtain ⟨g, hg, h⟩ := hu
  exact ⟨∑' j, g j, eq_of_tendsto_Lp_blocks hg
    (sum_norm_blocks_le hs h).1.of_norm.tendsto_sum_tsum_nat⟩

theorem memBesov_lp_iff (σ : ℝ) (hr : r ≠ ⊤) (f : SpatialLp n r) :
    MemBesov σ r (f : 𝓢'(Space n, ℂ)) ↔
      eBlockSum σ (fun j ↦ blockLp hr j f) < ⊤ :=
  (memBesov_iff_of_blocks (fun j ↦ distribBlock_lp hr j f)).trans (mem_weightedFamily_iff _ _)

theorem memBesov_two_iff (σ : ℝ) (f : L2 n) :
    MemBesov σ 2 (f : 𝓢'(Space n, ℂ)) ↔ MemHs σ f :=
  (memBesov_iff_of_blocks (fun j ↦ distribBlock_two j f)).trans
    ((mem_weightedFamily_iff σ (fun j ↦ blockTwo j f)).trans (eBesovTwoSq_lt_top_iff σ f))

theorem memBesov_two_iff_exists (hs : 0 < σ) (u : 𝓢'(Space n, ℂ)) :
    MemBesov σ 2 u ↔ ∃ f : L2 n, u = (f : 𝓢'(Space n, ℂ)) ∧ MemHs σ f := by
  constructor
  · intro hu
    obtain ⟨f, rfl⟩ := hu.exists_lp hs
    exact ⟨f, rfl, (memBesov_two_iff _ _).mp hu⟩
  · rintro ⟨f, rfl, hf⟩
    exact (memBesov_two_iff _ _).mpr hf

end Strauss.Ten
