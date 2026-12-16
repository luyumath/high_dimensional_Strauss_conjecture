module

import Strauss
import Mathlib.Tactic.NormNum

open Strauss MeasureTheory

-- Shared objects and the identity in (1.7). No PDE theorem is assumed here.
#check Strauss.Space
#check Strauss.time
#check Strauss.timeMeasure
#check Strauss.spaceTimeMeasure
#check Strauss.pConf
#check Strauss.m
#check Strauss.alpha
#check Strauss.sCrit
#check Strauss.q
#check Strauss.Ten.s
#check Strauss.Ten.rho0
#check Strauss.Ten.rho1
#check Strauss.Ten.s_eq_sCrit
#print axioms Strauss.Ten.s_eq_sCrit

example (n : ℕ) : spaceTimeMeasure n =
    (volume.restrict (Set.Ici (0 : ℝ))).prod (volume : Measure (EuclideanSpace ℝ (Fin n))) := rfl

example : pConf 11 (by decide) = 7 / 5 ∧ m 11 = 5 := by
  norm_num [pConf, m]

-- The integer regularity inside the interval of Theorem 1.2.
example : Ten.s (19 / 7) (by norm_num) (by norm_num) = 3 := by
  norm_num [Ten.s]
