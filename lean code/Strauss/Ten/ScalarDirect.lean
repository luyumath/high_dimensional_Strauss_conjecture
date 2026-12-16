module

public import Strauss.Ten.LineConvergence

/-! Lemma 5.A5. The scalar Sobolev estimate on the full real-valued class needed in §5.1. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace ContDiff
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


variable {s p : ℝ} {w : ℝ → ℝ}

theorem complexL2_smooth (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w)
    (hm : MemLp w 2 volume) :
    complexL2 hm = (lineData hw hc).toLp 2 := by
  apply Lp.ext
  exact (complexL2_ae hm).trans ((lineData hw hc).coeFn_toLp 2).symm

theorem complexL2_power_smooth (hp : 0 < p) (hw : ContDiff ℝ ∞ w)
    (hc : HasCompactSupport w) (hm : MemLp (absPower p ∘ w) 2 volume) :
    complexL2 hm = linePower hp hw hc := by
  apply Lp.ext
  exact (complexL2_ae hm).trans (linePower_ae hp hw hc).symm

theorem hsNorm_bound_of_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f : FourierL2 V} {K : ℝ} (hK : 0 ≤ K) (h : eHsSq s f ≤ ENNReal.ofReal (K^2)) :
    MemHs s f ∧ hsNorm s f ≤ K := by
  refine ⟨(eHsSq_lt_top_iff _ _).mp (h.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  exact (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) h)).trans_eq
    (Real.sqrt_sq hK)

/-- The second use of the Fourier subsequence and Fatou argument. -/
theorem scalar_direct_sq (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : MemLp w 2 volume), MemHs s (complexL2 hw) →
      MemLp w ⊤ volume ∧ ∃ hP : MemLp (absPower p ∘ w) 2 volume,
        eHsSq s (complexL2 hP) ≤
          ENNReal.ofReal (C * (lineMax w ^ (p-1))^2 * hsNorm s (complexL2 hw)^2) := by
  obtain ⟨C,hC,h⟩ := scalar_smooth hs hs' hp hsp
  have hs₀ : 0 ≤ s := by linarith
  have hs₁ : 1/2 < s := by linarith
  refine ⟨C,hC,fun {w} hw hf ↦ ?_⟩
  have htop := (line_embedding hs₁ hw hf).1
  refine ⟨htop,line_power_memLp hp hw htop,?_⟩
  obtain ⟨v,hv,hc,ht⟩ := exists_real_hs_approx hs₀ hw hf
  have hm (j : ℕ) : MemLp (v j) 2 volume := ((hc j).toSchwartzMap (hv j)).memLp 2 volume
  have hb (j : ℕ) : MemLp (v j) ⊤ volume := ((hc j).toSchwartzMap (hv j)).memLp ⊤ volume
  have hg (j : ℕ) : MemHs s (complexL2 (hm j)) := by
    rw [complexL2_smooth (hv j) (hc j)]
    exact memHs_schwartz hs₀ _
  have ht' : Tendsto (fun j ↦ hsNorm s (complexL2 (hm j) - complexL2 hw)) atTop (𝓝 0) := by
    simp_rw [fun j ↦ complexL2_smooth (hv j) (hc j) (hm j)]
    exact ht
  have ht₂ := tendsto_L2_of_hsNorm hs₀ hg hf ht'
  have htM := tendsto_lineMax hb htop (tendsto_lineMax_sub hs₁ hm hw hg hf ht')
  have htP := tendsto_line_power hp hm hw hb htop ht₂ htM
  have hlim := ENNReal.tendsto_ofReal
    ((((htM.rpow_const (Or.inr (sub_nonneg.mpr hp.le))).pow 2).const_mul C).mul
      ((tendsto_hsNorm hg hf ht').pow 2))
  refine eHsSq_fatou s htP hlim fun j ↦ ?_
  change eHsSq s (complexL2 (line_power_memLp hp (hm j) (hb j))) ≤
    ENNReal.ofReal (C * (lineMax (v j) ^ (p-1))^2 * hsNorm s (complexL2 (hm j))^2)
  rw [complexL2_power_smooth (zero_lt_one.trans hp) (hv j) (hc j),
    ENNReal.ofReal_mul (mul_nonneg hC.le (sq_nonneg _)), ofReal_hsNorm_sq (hg j),
    complexL2_smooth (hv j) (hc j)]
  exact (h (hv j) (hc j)).2

/-- The constant depends only on the two exponents. No bound on the input norm is assumed. -/
theorem scalar_direct (hs : 2 ≤ s) (hs' : s < 4) (hp : 1 < p) (hsp : s < p+1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ → ℝ} (hw : MemLp w 2 volume), MemHs s (complexL2 hw) →
      MemLp w ⊤ volume ∧ ∃ hP : MemLp (absPower p ∘ w) 2 volume,
        MemHs s (complexL2 hP) ∧
        hsNorm s (complexL2 hP) ≤ C * lineMax w ^ (p-1) * hsNorm s (complexL2 hw) := by
  obtain ⟨C,hC,h⟩ := scalar_direct_sq hs hs' hp hsp
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun {w} hw hf ↦ ?_⟩
  obtain ⟨ht,hP,he⟩ := h hw hf
  have hn := hsNorm_nonneg s (complexL2 hw)
  have hm := lineMax_nonneg w
  refine ⟨ht,hP,hsNorm_bound_of_sq (by positivity) ?_⟩
  rwa [mul_pow, mul_pow, Real.sq_sqrt hC.le]

end Strauss.Ten
