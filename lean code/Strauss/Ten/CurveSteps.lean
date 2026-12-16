module

public import Strauss.Ten.CurveGrid

/-! The approximants from §1.5, including the singleton at the right endpoint. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open Set

namespace Strauss.Ten
open Strauss.Free

variable {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)]
variable {v : ℝ → Lp ℝ r (volume : Measure (Space n))}
variable {F : ℕ → ℝ × Space n → ℝ} {t : ℝ} {k j : ℕ}

def curveStep (U : ℝ × Space n → ℝ) (k N : ℕ) : ℝ × Space n → ℝ :=
  {z : ℝ × Space n | z.1 ∈ Icc 0 (k:ℝ)}.indicator (fun z ↦ U (gridPoint N z.1,z.2))

theorem curveStep_end (U : ℝ × Space n → ℝ) (k N : ℕ) (x : Space n) :
    curveStep U k N (k,x) = U (k,x) := by
  rw [curveStep,indicator_of_mem (show (↑k,x) ∈ {z : ℝ × Space n | z.1 ∈ Icc 0 (k:ℝ)}
    from ⟨by simp,le_rfl⟩)]
  simp only [gridPoint_end]

theorem curveStep_zero (U : ℝ × Space n → ℝ) (k N : ℕ) (x : Space n) (ht : (k:ℝ) < t) :
    curveStep U k N (t,x) = 0 :=
  indicator_of_notMem (show (t,x) ∉ {z : ℝ × Space n | z.1 ∈ Icc 0 (k:ℝ)}
    from fun h ↦ ht.not_ge h.2) _

theorem curveSteps (hv : ContinuousOn v (Ici 0)) :
    ∃ F : ℕ → ℝ × Space n → ℝ, (∀ k, StronglyMeasurable (F k)) ∧
      ∀ k : ℕ, ∀ t ∈ Icc 0 (k:ℝ), eLpNorm (fun x ↦ F k (t,x) - v t x) r volume ≤
        ENNReal.ofReal ((1/2:ℝ)^k) := by
  have h := hv.comp_continuous (continuous_id.max (continuous_const (y := (0:ℝ))))
    (fun t ↦ le_max_right _ _)
  obtain ⟨U,hu,he⟩ := h.stronglyMeasurable.exists_stronglyMeasurable_jointLpRepresentative
  choose N hN using curve_mesh hv
  refine ⟨fun k ↦ curveStep U k (N k),fun k ↦ ?_,fun k t ht ↦ ?_⟩
  · exact (hu.comp_measurable (((measurable_gridPoint (N k)).comp measurable_fst).prodMk
      measurable_snd)).indicator (measurableSet_Icc.preimage measurable_fst)
  let q := gridPoint (N k) t
  have hq : 0 ≤ q := (gridPoint_cell _ ht.1).1.1
  have hrep : (fun x ↦ curveStep U k (N k) (t,x)) =ᵐ[volume] ⇑(v q) := by
    have ha := he q
    simp only [Function.comp_apply,id_eq,max_eq_left hq] at ha
    filter_upwards [ha] with x hx
    rw [curveStep,indicator_of_mem (show (t,x) ∈ {z : ℝ × Space n | z.1 ∈ Icc 0 (k:ℝ)} from ht)]
    exact hx
  have hb : (fun x ↦ curveStep U k (N k) (t,x) - v t x) =ᵐ[volume] ⇑(v q - v t) :=
    (hrep.sub (Filter.EventuallyEq.rfl)).trans (Lp.coeFn_sub _ _).symm
  rw [eLpNorm_congr_ae hb,← Lp.eNorm_def,← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hN k t ht)

end Strauss.Ten
