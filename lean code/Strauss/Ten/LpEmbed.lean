module

public import Strauss.Ten.BlockSum

/-! Bernstein and the geometric Cauchy–Schwarz sum in the local norm estimates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter
open scoped ENNReal LineDeriv

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}

variable {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] {σ α : ℝ}

theorem ae_eq_of_distrib_eq {f : SpatialLp n p} {g : SpatialLp n q}
    (h : (f : 𝓢'(Space n, ℂ)) = (g : 𝓢'(Space n, ℂ))) : f =ᵐ[volume] g := by
  have he := Rd.ae_eq_of_smulLeftCLM_eq (G := f) (H := g)
    (Function.HasTemperateGrowth.const 1) (by
      rw [TemperedDistribution.smulLeftCLM_const, one_smul, h])
  simpa only [one_mul] using he

theorem eFreqNorm_of_mem {g : ℕ → SpatialLp n p} (hg : Memℓp (weightedFamily σ g) 2) :
    eFreqNorm σ (fun j ↦ ‖g j‖ₑ) =
      ENNReal.ofReal ‖(⟨_, hg⟩ : SquareFamily (SpatialLp n p))‖ := by
  have he : eFreqNorm σ (fun j ↦ ‖g j‖ₑ) ^ 2 =
      ENNReal.ofReal ‖(⟨_, hg⟩ : SquareFamily (SpatialLp n p))‖ ^ 2 := by
    rw [eFreqNorm_sq_lp, eBlockSum_of_mem hg, ENNReal.ofReal_pow (norm_nonneg _)]
  exact le_antisymm ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.le)
    ((ENNReal.pow_le_pow_left_iff two_ne_zero).mp he.ge)

theorem weighted_block_sum (hs : α < σ) {g : ℕ → SpatialLp n p}
    (hg : Memℓp (weightedFamily σ g) 2) :
    Summable (fun j ↦ dyadic α j * ‖g j‖) ∧ ∑' j, dyadic α j * ‖g j‖ ≤
      embedConst (σ - α) * ‖(⟨_, hg⟩ : SquareFamily (SpatialLp n p))‖ := by
  let v : SquareFamily (SpatialLp n p) := ⟨_, hg⟩
  have he (j : ℕ) : ‖unweight (σ-α) v j‖ = dyadic α j * ‖g j‖ := by
    rw [norm_unweight]
    change dyadic (-(σ-α)) j * ‖weightedFamily σ g j‖ = _
    rw [norm_weightedFamily, ← mul_assoc, ← dyadic_add, show -(σ-α)+σ = α by ring]
  have h := summable_norm_unweight_le (sub_pos.mpr hs) v
  simp_rw [he] at h
  exact h

theorem eLpNorm_distrib_sum {f : SpatialLp n p} {g : ℕ → SpatialLp n q}
    (hg : ∀ j, distribBlock j (f : 𝓢'(Space n, ℂ)) = (g j : 𝓢'(Space n, ℂ)))
    (hs : Summable fun j ↦ ‖g j‖) :
    eLpNorm f q volume ≤ ENNReal.ofReal (∑' j, ‖g j‖) := by
  have he := ae_eq_of_distrib_eq (eq_of_tendsto_Lp_blocks hg hs.of_norm.tendsto_sum_tsum_nat)
  rw [eLpNorm_congr_ae he, ← Lp.eNorm_def, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hs)

theorem lpBesov_self (hs : 0 < σ) (ht : p ≠ ⊤) (f : SpatialLp n p)
    (hf : lpBesov σ ht f < ⊤) :
    ‖f‖ₑ ≤ ENNReal.ofReal (embedConst σ) * lpBesov σ ht f := by
  let g (j : ℕ) := blockLp ht j f
  have hg : Memℓp (weightedFamily σ g) 2 :=
    (memBesov_iff_of_blocks (g := g) (fun j ↦ distribBlock_lp ht j f)).mp
      ((memBesov_lp_iff_norm σ ht f).mpr hf)
  obtain ⟨h₁,h₂⟩ := sum_norm_blocks_le hs hg
  rw [Lp.eNorm_def, lpBesov, eFreqNorm_of_mem hg, ← ENNReal.ofReal_mul (embedConst_pos hs).le]
  exact (eLpNorm_distrib_sum (g := g) (fun j ↦ distribBlock_lp ht j f) h₁).trans
    (ENNReal.ofReal_le_ofReal h₂)

theorem lpBesov_gain (hpq : p ≤ q) (ht : p ≠ ⊤)
    (hs : (n : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹) < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpatialLp n p, lpBesov σ ht f < ⊤ →
      eLpNorm f q volume ≤ ENNReal.ofReal C * lpBesov σ ht f := by
  let β := (n : ℝ) * (p.toReal⁻¹ - q.toReal⁻¹)
  obtain ⟨A,hA,hb⟩ := bernstein_block hpq (fun _ : Fin 0 ↦ (0 : Space n))
  refine ⟨A * embedConst (σ-β), mul_pos hA (embedConst_pos (sub_pos.mpr hs)), fun f hf ↦ ?_⟩
  let g (j : ℕ) := blockLp ht j f
  have hg : Memℓp (weightedFamily σ g) 2 :=
    (memBesov_iff_of_blocks (g := g) (fun j ↦ distribBlock_lp ht j f)).mp
      ((memBesov_lp_iff_norm σ ht f).mpr hf)
  obtain ⟨h₁,h₂⟩ := weighted_block_sum hs hg
  have he (j : ℕ) : ∃ v : SpatialLp n q, distribBlock j (f : 𝓢'(Space n, ℂ)) =
      (v : 𝓢'(Space n, ℂ)) ∧ ‖v‖ ≤ A * (dyadic β j * ‖g j‖) := by
    obtain ⟨v,hv,hn⟩ := hb j _ (g j) (distribBlock_lp ht j f)
    refine ⟨v,hv,?_⟩
    simpa only [Nat.cast_zero, zero_add, mul_assoc, β] using hn
  choose v hv hn using he
  have hm := Summable.of_nonneg_of_le (fun j ↦ norm_nonneg (v j)) hn (h₁.mul_left A)
  refine (eLpNorm_distrib_sum hv hm).trans ?_
  rw [lpBesov, eFreqNorm_of_mem hg,
    ← ENNReal.ofReal_mul (mul_pos hA (embedConst_pos (sub_pos.mpr hs))).le, mul_assoc]
  refine ENNReal.ofReal_le_ofReal ((hm.tsum_le_tsum hn (h₁.mul_left A)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h₂ hA.le

theorem lpBesov_line_top (ht : p ≠ ⊤) (hs : p.toReal⁻¹ < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : SpatialLp 1 p, lpBesov σ ht f < ⊤ →
      eLpNorm f ⊤ volume ≤ ENNReal.ofReal C * lpBesov σ ht f :=
  lpBesov_gain (n := 1) (q := ⊤) le_top ht (by simpa using hs)

end Strauss.Ten
