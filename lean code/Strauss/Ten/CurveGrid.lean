module

public import Strauss.Ten.JointLp

/-! Finite left-endpoint meshes for the continuous curve lemma in §1.5. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

def gridPoint (N : ℕ) (t : ℝ) : ℝ := (⌊t * ↑(N+1)⌋₊ : ℝ) / ↑(N+1)

theorem measurable_gridPoint (N : ℕ) : Measurable (gridPoint N) :=
  (measurable_of_countable (fun j : ℕ ↦ (j : ℝ) / ↑(N+1))).comp
    ((measurable_id.mul_const (↑(N+1):ℝ)).nat_floor)

theorem gridPoint_end (N k : ℕ) : gridPoint N k = k := by
  unfold gridPoint
  rw [← Nat.cast_mul,Nat.floor_natCast,Nat.cast_mul,mul_div_cancel_right₀ _ (by positivity)]

theorem gridPoint_cell (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    gridPoint N t ∈ Icc 0 t ∧ dist (gridPoint N t) t < 1 / (↑N+1) := by
  have hN : 0 < (↑(N+1) : ℝ) := by positivity
  have hle : gridPoint N t ≤ t :=
    (div_le_iff₀ hN).mpr (Nat.floor_le (mul_nonneg ht hN.le))
  refine ⟨⟨by unfold gridPoint; positivity,hle⟩,?_⟩
  rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hle),
    show (↑N:ℝ)+1 = ↑(N+1) from by simp, lt_div_iff₀ hN]
  unfold gridPoint
  rw [sub_mul,div_mul_cancel₀ _ hN.ne']
  linarith [Nat.lt_floor_add_one (t * (↑(N+1):ℝ))]

theorem gridPoint_finite (N k : ℕ) {t : ℝ} (ht : t ≤ k) :
    ⌊t * (↑(N+1) : ℝ)⌋₊ ≤ k * (N+1) := by
  have h := Nat.floor_mono (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (↑(N+1) : ℝ)))
  rwa [← Nat.cast_mul,Nat.floor_natCast] at h

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
variable {v : ℝ → Lp ℝ r (volume : Measure (Space n))}

theorem curve_mesh (hv : ContinuousOn v (Ici 0)) (k : ℕ) :
    ∃ N : ℕ, ∀ t ∈ Icc 0 (k:ℝ), ‖v (gridPoint N t) - v t‖ ≤ (1/2:ℝ)^k := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (hv.mono (show Icc (0:ℝ) k ⊆ Ici 0 from Icc_subset_Ici_self))
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp hu ((1/2:ℝ)^k) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N,fun t ht ↦ ?_⟩
  obtain ⟨⟨ha,hb⟩,hc⟩ := gridPoint_cell N ht.1
  rw [← dist_eq_norm]
  exact (hd _ ⟨ha,hb.trans ht.2⟩ _ ht (hc.trans hN)).le

end Strauss.Ten
