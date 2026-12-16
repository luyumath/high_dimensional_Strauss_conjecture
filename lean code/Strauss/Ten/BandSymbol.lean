module

public import Strauss.Ten.BandCut
public import Strauss.Ten.BandSupport

/-! Closed dyadic annuli and reproducing multipliers in manuscript frequency. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Distribution Set Filter Topology
open scoped ENNReal

namespace Strauss.Ten
open Strauss.Free
variable {n : ℕ}


def dyad (j : ℤ) : ℝ := 2 ^ j

theorem dyad_pos (j : ℤ) : 0 < dyad j := zpow_pos two_pos j
theorem dyad_mono : Monotone dyad := fun _ _ h ↦ zpow_le_zpow_right₀ one_le_two h
theorem dyad_add (j k : ℤ) : dyad (j+k) = dyad j * dyad k := zpow_add₀ two_ne_zero _ _
theorem dyad_sub (j k : ℤ) : dyad (j-k) = dyad j / dyad k := zpow_sub₀ two_ne_zero _ _

def shell (j w : ℤ) : Set (Space 10) :=
  {η | dyad (j-w) ≤ ‖xi η‖ ∧ ‖xi η‖ ≤ dyad (j+w)}

def InBand (j : ℤ) (u : 𝓢'(Space 10, ℂ)) : Prop :=
  dsupport (𝓕 u : 𝓢'(Space 10, ℂ)) ⊆ shell j 1

def qBase : 𝓢(Space 10, ℂ) := 𝓕⁻ (bandCut_valid.symbol 0)

def qKernel (j : ℤ) : 𝓢(Space 10, ℂ) :=
  Rd.schwartzDilate (dyad j) (dyad_pos j).ne' qBase

def qSymbol (j : ℤ) : 𝓢(Space 10, ℂ) := 𝓕 (qKernel j)

theorem qSymbol_apply (j : ℤ) (η : Space 10) :
    qSymbol j η = (bandCut ((dyad j)⁻¹ • xi η) : ℂ) := by
  rw [qSymbol,qKernel,Rd.fourier_schwartzDilate_apply (dyad_pos j),qBase,
    fourier_fourierInv_eq,bandCut_valid.symbol_apply,TauCeti.phaseSymbol_zero,one_mul]
  rw [xi,xi,smul_comm]

theorem qKernel_L1 (j : ℤ) : eLpNorm (qKernel j) 1 volume = eLpNorm qBase 1 volume := by
  rw [qKernel,eLpNorm_schwartzDilate (dyad_pos j)]
  simp

theorem shell_one {j : ℤ} {η : Space 10} :
    η ∈ shell j 1 ↔ 1/2 ≤ ‖(dyad j)⁻¹ • xi η‖ ∧ ‖(dyad j)⁻¹ • xi η‖ ≤ 2 := by
  rw [shell,mem_ofPred_eq,dyad_sub,dyad_add,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (dyad_pos j)).le,
    le_inv_mul_iff₀ (dyad_pos j),inv_mul_le_iff₀ (dyad_pos j),show dyad 1 = 2 by norm_num [dyad],
    mul_one_div]

theorem qSymbol_plateau (j : ℤ) :
    tsupport (⇑(qSymbol j) - 1) ⊆ (shell j 1)ᶜ := by
  intro η hη he
  have h := shell_one.mp he
  have hc : Continuous (fun ζ : Space 10 ↦ (dyad j)⁻¹ • xi ζ) := by unfold xi; fun_prop
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hη
  filter_upwards [(bandCut_near h.1 h.2).comp_tendsto (hc.tendsto η)] with ζ hζ
  change bandCut ((dyad j)⁻¹ • xi ζ) = 1 at hζ
  rw [Pi.sub_apply,qSymbol_apply,hζ,Complex.ofReal_one,Pi.one_apply,sub_self,Pi.zero_apply]

theorem q_reproduce {j : ℤ} {u : 𝓢'(Space 10, ℂ)} (hu : InBand j u) :
    TemperedDistribution.fourierMultiplierCLM ℂ (qSymbol j) u = u :=
  TemperedDistribution.fourierMultiplierCLM_eq_self_of_isVanishingOn
    ((vanishing_compl_dsupport _).mono (compl_subset_compl.mpr hu))
    (qSymbol j).hasTemperateGrowth (qSymbol_plateau j)

theorem qSymbol_support (j : ℤ) : tsupport (⇑(qSymbol j)) ⊆ shell j 2 := by
  intro η hη
  have hc : Continuous (fun ζ : Space 10 ↦ (dyad j)⁻¹ • xi ζ) := by unfold xi; fun_prop
  have hh : (dyad j)⁻¹ • xi η ∈ tsupport bandCut := by
    by_contra hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hη
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (hc.tendsto η)] with ζ hζ
    change bandCut ((dyad j)⁻¹ • xi ζ) = 0 at hζ
    rw [qSymbol_apply,hζ,Complex.ofReal_zero,Pi.zero_apply]
  obtain ⟨hl,hr⟩ := bandCut_valid.supp hh
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr (dyad_pos j)).le] at hl hr
  rw [shell,mem_ofPred_eq,dyad_sub,dyad_add,show dyad 2 = 4 by norm_num [dyad],← mul_one_div]
  exact ⟨(lt_inv_mul_iff₀ (dyad_pos j)).mp hl |>.le, (inv_mul_lt_iff₀ (dyad_pos j)).mp hr |>.le⟩

end Strauss.Ten
