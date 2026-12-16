module

public import Strauss.Ten.WeakTerm
public import Strauss.Ten.BallEnergy
public import Strauss.Free.Cauchy

/-! The real compactly supported initial data of Theorem 1.2 in the L² and Laplacian coordinates. -/

@[expose] public noncomputable section
open MeasureTheory FourierTransform Laplacian
open scoped SchwartzMap RealInnerProductSpace
open Filter Topology
open scoped ENNReal
open scoped ContDiff

namespace Strauss.Ten
open Strauss.Free

variable {f g : Space 10 → ℝ} {σ R : ℝ}
variable (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)

def smoothInitial : L2 10 := (complexify (hfc.toSchwartzMap hf)).toLp 2 volume

def initialLap : L2 10 := (complexify (Δ (hfc.toSchwartzMap hf))).toLp 2 volume

theorem smoothInitial_ae :
    ⇑(smoothInitial hf hfc) =ᵐ[volume] (fun x ↦ (f x : ℂ)) :=
  (complexify (hfc.toSchwartzMap hf)).coeFn_toLp 2 volume

theorem smoothInitial_scaled (ε : ℝ) :
    ⇑((ε : ℂ) • smoothInitial hf hfc) =ᵐ[volume] (fun x ↦ (↑(ε * f x) : ℂ)) := by
  filter_upwards [Lp.coeFn_smul (ε:ℂ) (smoothInitial hf hfc),smoothInitial_ae hf hfc] with x hx hy
  rw [hx,Pi.smul_apply,smul_eq_mul,hy,Complex.ofReal_mul]

theorem smoothInitial_real : AEReal (⇑(smoothInitial hf hfc)) := by
  filter_upwards [smoothInitial_ae hf hfc] with x hx
  rw [hx,Complex.ofReal_im]

theorem initialLap_real : AEReal (⇑(initialLap hf hfc)) := by
  unfold initialLap
  filter_upwards [(complexify (Δ (hfc.toSchwartzMap hf))).coeFn_toLp 2 volume] with x hx
  rw [hx,complexify_apply,Complex.ofReal_im]

theorem smoothInitial_mem (hσ : 0 ≤ σ) : MemHs σ (smoothInitial hf hfc) :=
  memHs_schwartz hσ _

theorem initialLap_mem (hσ : 0 ≤ σ) : MemHs σ (initialLap hf hfc) :=
  memHs_schwartz hσ _

theorem HasLap.smul {h a : L2 10} (ha : HasLap h a) (c : ℂ) :
    HasLap (c • h) (c • a) := by
  rw [HasLap,Lp.toTemperedDistribution_smul,Lp.toTemperedDistribution_smul,
    ← TemperedDistribution.laplacianCLM_apply,map_smul,TemperedDistribution.laplacianCLM_apply,ha]

theorem smoothInitial_lap (ε : ℝ) :
    HasLap ((ε:ℂ) • smoothInitial hf hfc) ((ε:ℂ) • initialLap hf hfc) := by
  apply HasLap.smul
  unfold smoothInitial initialLap
  rw [complexify_laplacian]
  exact hasLap_schwartz _

end Strauss.Ten
