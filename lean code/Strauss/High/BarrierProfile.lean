module

public import Strauss.High.ConeCut
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Shifted profiles and the cutoff in t − |x|. The cutoff is locally constant at the spatial origin. -/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Strauss.High.Grid

variable {n : ℕ} {p a m₀ R b y r s t χ d : ℝ}
variable {x : Space n} {z : ℝ × Space n}

def barrierQ (R : ℝ) (z : ℝ × Space n) : ℝ :=
  (1 + z.1 + R)^2 + ‖z.2‖^2

def barrierF (a R : ℝ) (z : ℝ × Space n) : ℝ :=
  barrierQ R z ^ (-(a+3)/2)

def coneCut (R b : ℝ) (z : ℝ × Space n) : ℝ :=
  smoothCut (-R) (-b) (z.1 - ‖z.2‖)

def barrierPsi (a R b : ℝ) (z : ℝ × Space n) : ℝ :=
  coneCut R b z * (z.1 * barrierF a R z)

def barrierPhi (a R b : ℝ) (z : ℝ × Space n) : ℝ :=
  coneCut R b z * (z.1^3 * barrierF a R z)

theorem barrierQ_pos (hR : 0 < R) (hz : z ∈ forwardDomain n) : 0 < barrierQ R z :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (add_pos
    (add_pos_of_pos_of_nonneg zero_lt_one hz) hR)) (sq_nonneg _)

theorem barrierF_pos (a : ℝ) (hR : 0 < R) (hz : z ∈ forwardDomain n) : 0 < barrierF a R z :=
  Real.rpow_pos_of_pos (barrierQ_pos hR hz) _

theorem barrierQ_smooth (R : ℝ) : ContDiff ℝ ∞ (barrierQ (n := n) R) :=
  (((contDiff_const.add contDiff_fst).add contDiff_const).pow 2).add
    (contDiff_snd.norm_sq ℝ)

theorem barrierF_smooth (a : ℝ) (hR : 0 < R) (hz : z ∈ forwardDomain n) :
    ContDiffAt ℝ ∞ (barrierF a R) z :=
  (barrierQ_smooth R).contDiffAt.rpow_const_of_ne (barrierQ_pos hR hz).ne'

theorem coneCut_one (hbR : b < R) (hx : ‖z.2‖ ≤ z.1+b) : coneCut R b z = 1 :=
  smoothCut_one (neg_lt_neg hbR) (by linarith)

theorem coneCut_zero (b : ℝ) (hx : z.1+R ≤ ‖z.2‖) : coneCut R b z = 0 :=
  smoothCut_zero (-b) (by linarith)

theorem coneCut_one_near (hbR : b < R) (hx : ‖z.2‖ < z.1+b) :
    coneCut R b =ᶠ[𝓝 z] fun _ => 1 :=
  have he : ∀ᶠ y in 𝓝 z, ‖y.2‖ < y.1+b :=
    continuous_snd.norm.continuousAt.eventually_lt
      (continuous_fst.add continuous_const).continuousAt hx
  he.mono fun _ hy => coneCut_one hbR hy.le

theorem coneCut_smooth (hb : 0 < b) (hbR : b < R) (hz : z ∈ forwardDomain n) :
    ContDiffAt ℝ ∞ (coneCut R b) z :=
  (eq_or_ne z.2 0).elim
    (fun h => contDiffAt_const.congr_of_eventuallyEq
      (coneCut_one_near hbR ((congrArg norm h).trans_lt
        (by simpa only [norm_zero] using add_pos_of_nonneg_of_pos (show 0 ≤ z.1 from hz) hb))))
    (fun h => (smoothCut_smooth (neg_lt_neg hbR)).contDiffAt.comp z
      (contDiffAt_fst.sub (contDiffAt_snd.norm ℝ h)))

theorem barrierPhi_smooth (a : ℝ) (hb : 0 < b) (hbR : b < R) :
    ContDiffOn ℝ ∞ (barrierPhi (n := n) a R b) (forwardDomain n) :=
  fun _ hz => ((coneCut_smooth hb hbR hz).mul
    ((contDiffAt_fst.pow 3).mul (barrierF_smooth a (hb.trans hbR) hz))).contDiffWithinAt

theorem barrierPsi_smooth (a : ℝ) (hb : 0 < b) (hbR : b < R) :
    ContDiffOn ℝ ∞ (barrierPsi (n := n) a R b) (forwardDomain n) :=
  fun _ hz => ((coneCut_smooth hb hbR hz).mul
    (contDiffAt_fst.mul (barrierF_smooth a (hb.trans hbR) hz))).contDiffWithinAt

end Strauss.High.Grid
end
