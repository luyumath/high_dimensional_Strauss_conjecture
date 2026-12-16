module

public import Strauss.Free.Symbols
public import Strauss.Free.Vendor.TauCeti.Analysis.Calculus.ContDiff.UniformLeibniz
public import Strauss.Free.Vendor.TauCeti.Analysis.Calculus.SmoothSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-! Uniform convergence of the two multiplier series and all their derivatives (Lemma 2.A1). -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology Metric

namespace Strauss.Free
variable {n : ℕ}

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a q : E → ℝ} {K : Set E}

private def summand (r : ℕ) (a q : E → ℝ) (j : ℕ) : E → ℝ :=
  ((-1 : ℝ) ^ j / (Nat.factorial (2 * j + r) : ℝ)) • (fun x ↦ a x * q x ^ j)

private theorem deriv_power_bound (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    {N : ℕ} {A B : ℝ} (ha' : ∀ i ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ i a x‖ ≤ A)
    (hq' : ∀ i ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ i q x‖ ≤ B) (j : ℕ) :
    ∀ i ≤ N, ∀ x ∈ K, ‖iteratedFDeriv ℝ i (fun y ↦ a y * q y ^ j) x‖ ≤
      A * (2 ^ N * B) ^ j := by
  induction j with
  | zero => simpa only [pow_zero, mul_one] using ha'
  | succ j ih =>
    intro i hi x hx
    have h := TauCeti.norm_iteratedFDeriv_smul_le_of_uniform_bounds
      isOpen_univ (Set.mem_univ x)
      ((ha.mul (hq.pow j)).of_le (by simp : (N : ℕ∞ω) ≤ ∞)).contDiffOn
      (hq.of_le (by simp : (N : ℕ∞ω) ≤ ∞)).contDiffOn
      (fun k hk ↦ ih k hk x hx) (fun k hk ↦ hq' k hk x hx) i hi
    simp only [smul_eq_mul, mul_assoc] at h
    simp only [pow_succ]
    convert h using 1
    ring

private theorem summable_bound (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hK : IsCompact K) (r N : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i ≤ N, ∀ j, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (summand r a q j) x‖ ≤ v j := by
  obtain ⟨A, hA, ha'⟩ := (ha.of_le (by simp : (N : ℕ∞ω) ≤ ∞)).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ hK (Set.subset_univ K)
  obtain ⟨B, hB, hq'⟩ := (hq.of_le (by simp : (N : ℕ∞ω) ≤ ∞)).contDiffOn.exists_nonneg_bound_iteratedFDeriv_of_isOpen
    isOpen_univ hK (Set.subset_univ K)
  refine ⟨_, (Real.summable_pow_div_factorial (2 ^ N * B)).mul_left A, ?_⟩
  intro i hi j x hx
  have h := deriv_power_bound ha hq ha' hq' j i hi x hx
  have hf : (Nat.factorial j : ℝ) ≤ (Nat.factorial (2 * j + r) : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega : j ≤ 2 * j + r)
  rw [summand, iteratedFDeriv_const_smul_apply
    (((ha.mul (hq.pow j)).of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt), norm_smul]
  simp only [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_natCast,
    one_div, inv_mul_eq_div, ← mul_div_assoc]
  exact div_le_div₀ (by positivity) h (by positivity) hf

private theorem uniform_of_hasSum [FiniteDimensional ℝ E] (ha : ContDiff ℝ ∞ a)
    (hq : ContDiff ℝ ∞ q) (hK : IsCompact K) {r : ℕ} {m : E → ℝ}
    (hs : ∀ x, HasSum (fun j ↦ summand r a q j x) (m x)) :
    HasSumUniformlyOn (summand r a q) m K ∧
    ∀ k : ℕ, HasSumUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (summand r a q j))
      (iteratedFDeriv ℝ k m) K := by
  have he : m = fun x ↦ ∑' j, summand r a q j x :=
    funext fun x ↦ (hs x).tsum_eq.symm
  rw [he]
  constructor
  · obtain ⟨v, hv, hb⟩ := summable_bound ha hq hK r 0
    exact HasSumUniformlyOn.of_norm_le_summable hv fun j x hx ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hb 0 le_rfl j x hx
  intro k
  obtain ⟨v, hv, hb⟩ := summable_bound ha hq hK r k
  have hd : ∀ j, ContDiff ℝ ∞ (summand r a q j) := fun j ↦
    (ha.mul (hq.pow j)).const_smul ((-1 : ℝ) ^ j / (Nat.factorial (2 * j + r) : ℝ))
  refine (HasSumUniformlyOn.of_norm_le_summable hv (hb k le_rfl)).congr_right ?_
  intro x _
  symm
  apply TauCeti.iteratedFDeriv_tsum_of_locally_summable (N := ⊤) hd _ le_top x
  intro z
  refine ⟨1, one_pos, fun i _ ↦ ?_⟩
  obtain ⟨w, hw, hw'⟩ := summable_bound ha hq (isCompact_closedBall z 1) r i
  exact ⟨w, hw, fun j y hy ↦ hw' i le_rfl j y (ball_subset_closedBall hy)⟩

end

/-- Both series converge locally uniformly even after taking any number of joint
time and frequency derivatives. The squared phase avoids division at zero. -/
theorem uniform_cosine {K : Set (ℝ × Space n)} (hK : IsCompact K) :
    let c := fun (j : ℕ) (z : ℝ × Space n) ↦ (-1 : ℝ) ^ j * z.1 ^ (2 * j) *
      (‖xi z.2‖ ^ 2) ^ j / (Nat.factorial (2 * j) : ℝ)
    let m := fun z : ℝ × Space n ↦ cosine z.1 z.2
    HasSumUniformlyOn c m K ∧
    ∀ k : ℕ, HasSumUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (c j)) (iteratedFDeriv ℝ k m) K := by
  intro c m
  have he : c =
      summand 0 (fun _ ↦ 1) (fun z ↦ (z.1 * ‖xi z.2‖) ^ 2) := by
    funext j z
    simp only [c, summand, Pi.smul_apply, smul_eq_mul, one_mul, mul_pow, ← pow_mul, add_zero]
    ring
  rw [he]
  apply uniform_of_hasSum contDiff_const contDiff_phase_sq hK
  intro x
  rw [← he]
  exact hasSum_cosine x.1 x.2

theorem uniform_sine {K : Set (ℝ × Space n)} (hK : IsCompact K) :
    let c := fun (j : ℕ) (z : ℝ × Space n) ↦ (-1 : ℝ) ^ j * z.1 ^ (2 * j + 1) *
      (‖xi z.2‖ ^ 2) ^ j / (Nat.factorial (2 * j + 1) : ℝ)
    let m := fun z : ℝ × Space n ↦ sine z.1 z.2
    HasSumUniformlyOn c m K ∧
    ∀ k : ℕ, HasSumUniformlyOn (fun j ↦ iteratedFDeriv ℝ k (c j)) (iteratedFDeriv ℝ k m) K := by
  intro c m
  have he : c =
      summand 1 Prod.fst (fun z ↦ (z.1 * ‖xi z.2‖) ^ 2) := by
    funext j z
    simp only [c, summand, Pi.smul_apply, smul_eq_mul, mul_pow, ← pow_mul, pow_succ z.1]
    ring
  rw [he]
  apply uniform_of_hasSum contDiff_fst contDiff_phase_sq hK
  intro x
  rw [← he]
  exact hasSum_sine x.1 x.2

end Strauss.Free
