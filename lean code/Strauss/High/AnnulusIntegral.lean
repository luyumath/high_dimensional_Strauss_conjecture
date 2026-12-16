module

public import Strauss.High.AnnulusPartition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Absolute summability in L¹ and reconstruction, omitting the single null frequency. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Space n → E}

def annulusPart (F : Space n → E) (j : ℤ) (ξ : Space n) : E :=
  annulusCut ((2:ℝ)^(-j)*‖ξ‖) • F ξ

theorem annulusPart_integrable (hi : Integrable F) (j : ℤ) :
    Integrable (annulusPart F j) := by
  have hc : Continuous (fun ξ : Space n => annulusCut ((2:ℝ)^(-j)*‖ξ‖)) :=
    annulusCut_smooth.continuous.comp (continuous_const.mul continuous_norm)
  refine hi.norm.mono' (hc.stronglyMeasurable.aestronglyMeasurable.smul
    hi.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  change ‖annulusCut _ • F ξ‖ ≤ ‖F ξ‖
  rw [norm_smul_of_nonneg (annulusCut_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((sub_le_self _
    (smoothCut_nonneg _ _ _)).trans (smoothCut_le_one (by norm_num) _))

theorem annulusPart_ae (hn : 0 < n) (F : Space n → E) :
    ∀ᵐ ξ ∂volume, HasSum (fun j => annulusPart F j ξ) (F ξ) ∧
      HasSum (fun j => ‖annulusPart F j ξ‖) ‖F ξ‖ := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  filter_upwards [volume.ae_ne (0 : Space n)] with ξ hξ
  have hp := annulus_partition (norm_pos_iff.mpr hξ)
  constructor
  · simpa only [annulusPart, one_smul] using hp.smul_const (F ξ)
  · simpa only [annulusPart, norm_smul_of_nonneg (annulusCut_nonneg _), one_mul] using
      hp.mul_right ‖F ξ‖

theorem annulusPart_norms (hn : 0 < n) (hi : Integrable F) :
    HasSum (fun j => ∫ ξ, ‖annulusPart F j ξ‖) (∫ ξ, ‖F ξ‖) := by
  have h := (annulusPart_ae hn F).mono (fun _ ha => ha.2)
  exact hasSum_integral_of_dominated_convergence (fun j ξ => ‖annulusPart F j ξ‖)
    (fun j => (annulusPart_integrable hi j).norm.aestronglyMeasurable)
    (fun j => ae_of_all _ fun ξ => le_of_eq (Real.norm_of_nonneg (norm_nonneg _)))
    (h.mono fun _ ha => ha.summable)
    (hi.norm.congr (h.mono fun _ ha => ha.tsum_eq.symm)) h

theorem annulusPart_integrals (hn : 0 < n) (hi : Integrable F) :
    HasSum (fun j => ∫ ξ, annulusPart F j ξ) (∫ ξ, F ξ) := by
  have hs := hasSum_integral_of_summable_integral_norm (annulusPart_integrable hi)
    (annulusPart_norms hn hi).summable
  have he : (∫ ξ, ∑' j, annulusPart F j ξ) = ∫ ξ, F ξ :=
    integral_congr_ae ((annulusPart_ae hn F).mono fun _ h => h.1.tsum_eq)
  exact he ▸ hs

end Strauss.High.Grid
end
