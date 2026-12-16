module

public import Strauss.Ten.StrongTime
public import Strauss.Ten.FiniteClosed

/-! The Bochner Besov ball has closed image in the weaker mixed Lᵖ space. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] {σ : ℝ} (hs : 0 < σ) (hr : r ≠ ⊤)
  {a : ℝ≥0∞} [Fact (1 ≤ a)] {μ : Measure ℝ}

def timeDown (n : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)] (μ : Measure ℝ) :
    Lp (StrongBesov n hs hr) a μ →L[ℂ] Lp (SpatialLp n r) a μ :=
  (strongDown hs hr n).compLpL a μ

theorem timeDown_ae (z : Lp (StrongBesov n hs hr) a μ) :
    ⇑(timeDown hs hr n a μ z) =ᵐ[μ] strongDown hs hr n ∘ ⇑z :=
  (strongDown hs hr n).coeFn_compLpL z

theorem timeDown_injective (n : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)] (μ : Measure ℝ) :
    Function.Injective (timeDown hs hr n a μ) := by
  intro z w he
  refine Lp.ext (strong_path_unique hs hr ?_)
  exact (timeDown_ae hs hr z).symm.trans (he ▸ timeDown_ae hs hr w)

theorem timeDown_size (z : Lp (StrongBesov n hs hr) a μ) :
    timeBesov σ hr (timeDown hs hr n a μ z) a μ = ‖z‖ₑ :=
  (timeBesov_eq_strong hs hr (Lp.aestronglyMeasurable z) (timeDown_ae hs hr z).symm).trans
    (Lp.eNorm_def z).symm

def strongBall (n : ℕ) (a : ℝ≥0∞) [Fact (1 ≤ a)] (μ : Measure ℝ) (M : ℝ) :
    Set (Lp (SpatialLp n r) a μ) :=
  (timeDown hs hr n a μ) '' {z | ‖z‖ ≤ M}

theorem mem_strongBall {M : ℝ} (hM : 0 ≤ M) (v : Lp (SpatialLp n r) a μ) :
    v ∈ strongBall hs hr n a μ M ↔ timeBesov σ hr v a μ ≤ ENNReal.ofReal M := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [timeDown_size,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hz
  · intro hv
    have hm : MemTimeBesov σ hr v a μ :=
      ⟨Lp.aestronglyMeasurable v,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv⟩
    obtain ⟨hw,he,_⟩ := timeBesov_strong hs hr (zero_lt_one.trans_le Fact.out).ne' hm
    let z := hw.toLp _
    have hz : timeDown hs hr n a μ z = v := by
      refine Lp.ext ((timeDown_ae hs hr z).trans ?_)
      filter_upwards [hw.coeFn_toLp,he] with t ht ht'
      rw [Function.comp_apply,ht]
      exact ht'
    refine ⟨z,?_,hz⟩
    rw [← hz,timeDown_size,← ofReal_norm] at hv
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hv

theorem strongBall_closed (n : ℕ) (ht : a ≠ ⊤) (μ : Measure ℝ) {M : ℝ} (hM : 0 ≤ M) :
    IsClosed (strongBall hs hr n a μ M) := by
  have he : strongBall hs hr n a μ M =
      {v : Lp (SpatialLp n r) a μ | timeBesov σ hr v a μ ≤ ENNReal.ofReal M} :=
    Set.ext (mem_strongBall hs hr hM)
  rw [he]
  exact isClosed_timeBesov_le σ hr ht _

end Strauss.Ten
