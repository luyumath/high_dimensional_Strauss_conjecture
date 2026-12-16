module

public import Strauss.High.WeightedHalf
public import Strauss.High.WeightedSplit
public import Strauss.High.WeightedIncrement
public import Strauss.High.WeightedDrop
public import Strauss.High.WeightedLocalMass
public import Strauss.High.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single family of patches in Section 6, steps (3) and (4). -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

open Strauss.Weak
open scoped Classical
variable {n : ℕ} {p L R t M c C σ δ r : ℝ} {s : Finset (Index n)} {x : Space n}
variable {ι : Type*} {I : Finset ι}
variable {V : Type*} [NormedAddCommGroup V]
variable {ξ : Index n → ℝ} {F : Set (ℝ × Space n)}
variable {a b d : Index n → Space n → ℝ} {g : Index n → Space n → V}
variable {W : ℝ × Space n → ℝ}

structure WeightedPatchAt (p : ℝ) (hp : 1 < p) (W : Space n → ℝ) (L R t M c C : ℝ) (ξ : Index n → ℝ)
    (a b d : Index n → Space n → ℝ) (g : Index n → Space n → V) (i : Index n) : Prop where
  pos : ∀ x, 0 ≤ a i x
  val : Continuous (a i) ∧ HasCompactSupport (a i)
  grad : Continuous (g i) ∧ HasCompactSupport (g i)
  box : Integrable (b i)
  tt : Integrable (d i)
  van : ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ b i x = 0 ∧ g i x = 0
  point : t ∈ outer L i.1 → ∀ x ∈ cube R i.2,
    patchCoeff p * W x * (a i x ^ p + M^(p-1)*a i x) - ξ i/6 ≤ b i x
  high : (∫ x, weightedCost p hp (W x) R (a i x) (g i x) + L^2/R^2 * |d i x|) ≤ C * mass R ξ i
  low : t ∈ core L i.1 → c * mass R ξ i ≤ ∫ x, W x * a i x ^ p

theorem weighted_patch_sums (hp : 1 < p) (hW : IsWeight W) (ht₀ : 0 ≤ t) (hl : 0 < L) (hr : 0 < R) (hm : 0 ≤ M) (hC : 0 < C)
    (hsmall : R^2/L^2 + M^(p-1)*R^2 ≤ gamma0 p c C) {i : Index n} (hx : 0 < ξ i)
    (h : WeightedPatchAt p hp (fun x => W (t,x)) L R t M c C ξ a b d g i) (hb : (∫ x, b i x) ≤ ∫ x, |d i x|) :
    (∫ x, weightedCost p hp (W (t,x)) R (a i x) (g i x)) ≤ C * mass R ξ i ∧
    (∫ x, b i x + upperCoeff p * M^(p-1) * a i x) ≤ C * upperCoeff p * gamma0 p c C * mass R ξ i := by
  have ha : Integrable (a i) := h.val.1.integrable_of_hasCompactSupport h.val.2
  obtain ⟨hv,ha',hd'⟩ := weighted_split_cost hp (fun x => (hW.2 (t,x) ht₀).1.le) hl hr h.pos ha h.tt
    (weightedCost_integrable (σ := R) hp hW ht₀ h.val h.grad).2 h.high
  exact ⟨hv, cutoff_cost hp hm hC.le (mul_nonneg hx.le measureReal_nonneg) hsmall
    ha h.box hb ha' hd'⟩

set_option maxHeartbeats 1400000 in
/-- The same patches at time t give the pointwise bound, the increment estimate,
the mass decrease and every local lower bound. -/
theorem assemble_weighted_at (hp : 1 < p) (hW : IsWeight W) (ht₀ : 0 ≤ t) (hc : 0 < c) (hC : 0 < C)
    (hL : 0 < L) (hr : 0 < R) (hσ : R ≤ σ) (hm : 0 ≤ M)
    (hsmall : R^2/L^2 + M^(p-1)*R^2 ≤ gamma0 p c C)
    (hs : (s : Set (Index n)) = selected F L R) (hx : ∀ i ∈ s, 0 < ξ i)
    {e v e' : Space n → ℝ}
    (ho : ∀ i ∈ s, t ∈ closedOuter L i.1 → ∀ x ∈ closedCube R i.2,
      ξ i ≤ e x ∧ e x ≤ 2 * ξ i ∧ |v x| ≤ M)
    (he : Integrable e) (hn : ∀ x, 0 ≤ e x) (he' : Integrable e')
    (hid : ∀ x, e' x = e x + (∑ i ∈ s, b i x) -
      W (t,x) * (|v x + ∑ i ∈ s, a i x|^p - |v x|^p))
    (h : ∀ i ∈ s, WeightedPatchAt p hp (fun x => W (t,x)) L R t M c C ξ a b d g i)
    (hb : ∀ i ∈ s, (∫ x, b i x) ≤ ∫ x, |d i x|) :
    (∀ x, e x / 2 ≤ e' x) ∧
    (∫ x, weightedCost p hp (W (t,x)) σ (∑ i ∈ s, a i x) (∑ i ∈ s, g i x)) ≤ 3^p * C * (∫ x, e x) ∧
    (∫ x, e' x) ≤ (1 + cTwo p C * gamma0 p c C) * (∫ x, e x) -
      cOne p c * ∫ x in slice F t, e x ∧
    ∀ D B : Set (Space n), (∀ x ∈ closure D, (t,x) ∈ F) →
      2 * Real.sqrt n * R < sInf (Set.image2 dist (closure D) Bᶜ) →
      c/2 * (∫ x in D, e x) ≤ ∫ x in B, (∑ i ∈ s, a i x) ^ p := by
  have ha := fun i hi => (h i hi).pos
  have hz : ∀ i ∈ s, ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ b i x = 0 :=
    fun i hi x hz => ⟨((h i hi).van x hz).1, ((h i hi).van x hz).2.1⟩
  have hcyl := fun i hi (ht : t ∈ outer L i.1) x (hy : x ∈ cube R i.2) =>
    ho i hi (outer_closed L _ ht) x (cube_subset R _ hy)
  have hhalf (x : Space n) : e x / 2 ≤ e' x := by
    rw [hid]
    exact weighted_half_residual hp (hW.2 (t,x) ht₀).1.le hm hL hr (hn x) (ξ := ξ) (a := fun i => a i x) (b := fun i => b i x)
      (t := t) (x := x) (s := s) (fun i hi => ha i hi x) (fun i hi => hz i hi x)
      fun i hi ht hy => ⟨(hcyl i hi ht x hy).2.2, (hcyl i hi ht x hy).1, (h i hi).point ht x hy⟩
  have hosc := fun i hi ht x hy => And.intro (ho i hi ht x hy).1 (ho i hi ht x hy).2.1
  have hA := count_upper hL hr he hn hosc
  have hB := count_lower hL hr hs he hn hosc
  have hi := fun i hi => weightedCost_integrable (σ := R) hp hW ht₀ (h i hi).val (h i hi).grad
  have hall := weightedCost_integrable (σ := σ) hp hW ht₀
    (sum_compact fun i hi => (h i hi).val) (sum_compact fun i hi => (h i hi).grad)
  have hall' := cost_integrable (R := σ) hp (sum_compact fun i hi => (h i hi).val)
    (sum_compact fun i hi => (h i hi).grad)
  have hu := fun i hi => weighted_patch_sums hp hW ht₀ hL hr hm hC hsmall (hx i hi) (h i hi) (hb i hi)
  have hz' : ∀ i ∈ s, ∀ x, ¬(t ∈ outer L i.1 ∧ x ∈ cube R i.2) → a i x = 0 ∧ g i x = 0 :=
    fun i hmem x hz => ⟨((h i hmem).van x hz).1, ((h i hmem).van x hz).2.2⟩
  have hinc := weighted_strong_increment hp (fun x => (hW.2 (t,x) ht₀).1.le) hL hr hσ hC.le ha hz' (fun i hmem => (hi i hmem).2)
    hall.2 (fun i hmem => (hu i (Finset.mem_filter.mp hmem).1).1) hA
  have hdp := weighted_drop_integral (fun x => hW.2 (t,x) ht₀) hp hm ha hz (fun i hmem ht x hy => (hcyl i hmem ht x hy).2.2)
    he he' hid (fun i hmem => (hi i hmem).1) fun i hmem =>
      (h i hmem).box.add (((h i hmem).val.1.integrable_of_hasCompactSupport
        (h i hmem).val.2).const_mul _)
  have hdec := sum_drop hp hc hC (a := fun i => ∫ x, b i x + upperCoeff p * M^(p-1) * a i x)
    (b := fun i => ∫ x, W (t,x) * a i x ^ p) (integral_nonneg hn) hA hB
    (fun i hmem => (hu i (Finset.mem_filter.mp hmem).1).2)
    (fun i hmem => (h i (Finset.mem_filter.mp hmem).1).low (Finset.mem_filter.mp hmem).2) hdp
  exact ⟨hhalf, hinc, hdec, weighted_local_mass hp (fun x => hW.2 (t,x) ht₀) hc.le hL hr hs he hn hosc a ha
    (fun i hmem => (hi i hmem).1) hall.1 hall'.1
    (fun i hmem x hy => (hz i hmem x fun hc' => hy hc'.2).1)
    (fun i hmem => (h i hmem).low)⟩

end Strauss.High.Grid
end
