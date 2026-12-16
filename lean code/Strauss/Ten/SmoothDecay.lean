module

public import Strauss.Ten.CoordinateSlice
public import Strauss.Ten.DerivSquare

/-! Decay of the smooth blocks in §5.1 on all coordinate spaces. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Distribution Metric
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

theorem reverse_space_lp (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)] (j k : ℕ)
      (u : 𝓢'(Space n, ℂ)) (f : SpatialLp n p) (g : (Fin k → Fin n) → SpatialLp n p),
      distribBlock (j+1) u = (f : 𝓢'(Space n, ℂ)) →
      (∀ a, ∂^{⇑b ∘ a} (f : 𝓢'(Space n, ℂ)) = (g a : 𝓢'(Space n, ℂ))) →
      ‖f‖ ≤ C ^ k * dyadic (-(k : ℝ)) (j+1) * ∑ a, ‖g a‖ := by
  obtain ⟨C,hC,h⟩ := b.exists_norm_le_div_pow_mul_sum_norm_of_iteratedLineDerivOp_eq (F := ℂ) 4
  refine ⟨C * (4 * Real.pi), by positivity, ?_⟩
  intro p hp j k u f g hf hg
  have ha := annulus_succ j u
  rw [hf] at ha
  rw [← innerRadius_ratio]
  exact h k (innerRadius_pos j) f g ha hg

theorem dyadic_decay_of_succ {α B : ℝ} (a : ℕ → ℝ)
    (h : ∀ j, a (j+1) ≤ B * dyadic α (j+1)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j, a j ≤ A * dyadic α j := by
  refine ⟨max (max 0 (a 0)) B, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  rintro (_|j)
  · rw [dyadic, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    exact (le_max_right _ _).trans (le_max_left _ _)
  exact (h j).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dyadic_pos _ _).le)

theorem smoothLpFamily_deriv (r : ℝ≥0∞) [Fact (1 ≤ r)] (v : 𝓢(Space n, ℂ))
    {k : ℕ} (m : Fin k → Space n) (j : ℕ) :
    ∂^{m} (smoothLpFamily r v j : 𝓢'(Space n, ℂ)) =
      (smoothLpFamily r (∂^{m} v) j : 𝓢'(Space n, ℂ)) := by
  have he := Rd.iteratedLineDerivOp_toLp_eq (p := r) (r := r) (smoothBlock j v) m
  rw [smoothBlock_deriv_comm] at he
  exact he

theorem norm_smoothLpFamily (ht : r ≠ ⊤) (j : ℕ) (v : 𝓢(Space n, ℂ)) :
    ‖smoothLpFamily r v j‖ ≤ kernelBound n * ‖v.toLp r‖ :=
  norm_smoothBlock_le ht j v

theorem norm_smoothBlock_decay (ht : r ≠ ⊤) (k : ℕ) (v : 𝓢(Space n, ℂ)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ j : ℕ, ‖smoothLpFamily r v j‖ ≤ A * dyadic (-(k : ℝ)) j := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  obtain ⟨C,hC,h⟩ := reverse_space_lp b
  let G (a : Fin k → Fin n) := kernelBound n * ‖(∂^{⇑b ∘ a} v).toLp r‖
  refine dyadic_decay_of_succ (B := C ^ k * ∑ a, G a)
    (fun j ↦ ‖smoothLpFamily r v j‖) (fun j ↦ ?_)
  have hf := distribBlock_smoothFamily r v (j+1)
  have hd (a : Fin k → Fin n) := smoothLpFamily_deriv r v (⇑b ∘ a) (j+1)
  have hn := h (p := r) j k _ _ (fun a ↦ smoothLpFamily r (∂^{⇑b ∘ a} v) (j+1)) hf hd
  refine hn.trans ?_
  have hu (a : Fin k → Fin n) :
      ‖smoothLpFamily r (∂^{⇑b ∘ a} v) (j+1)‖ ≤ G a :=
    norm_smoothLpFamily ht (j+1) (∂^{⇑b ∘ a} v)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ ↦ hu a))
    (mul_nonneg (pow_nonneg hC k) (dyadic_pos _ _).le)).trans ?_
  exact le_of_eq (mul_right_comm _ _ _)

theorem mem_weightedFamily_of_decay {σ τ : ℝ} (hs : σ < τ) (g : ℕ → SpatialLp n r)
    (h : ∃ A : ℝ, 0 ≤ A ∧ ∀ j, ‖g j‖ ≤ A * dyadic (-τ) j) :
    Memℓp (weightedFamily σ g) 2 := by
  obtain ⟨A,_,ha⟩ := h
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hb := (hasSum_dyadic_inv_sq (sub_pos.mpr hs)).summable.mul_left (A ^ 2)
  simp only [Real.rpow_two] at hb
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun j ↦ ?_) hb
  rw [← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  rw [norm_weightedFamily]
  refine (mul_le_mul_of_nonneg_left (ha j) (dyadic_pos _ _).le).trans_eq ?_
  rw [mul_left_comm, ← dyadic_add, show σ + -τ = -(τ-σ) by ring]

theorem memBesov_smooth (σ : ℝ) (ht : r ≠ ⊤) (v : 𝓢(Space n, ℂ)) :
    MemBesov σ r (v : 𝓢'(Space n, ℂ)) := by
  obtain ⟨k,hk⟩ := exists_nat_gt σ
  exact ⟨smoothLpFamily r v, distribBlock_smoothFamily r v,
    mem_weightedFamily_of_decay hk _ (norm_smoothBlock_decay ht k v)⟩

theorem smoothBesov_lt_top (σ : ℝ) (ht : r ≠ ⊤) (v : 𝓢(Space n, ℂ)) :
    smoothBesov σ r v < ⊤ :=
  (memBesov_smooth_iff σ r v).mp (memBesov_smooth σ ht v)

end Strauss.Ten
