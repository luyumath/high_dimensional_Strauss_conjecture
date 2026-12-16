-- Adapted for Strauss. Local imports follow the module paths in this tree. See SourceParts.csv for provenance.
-- Modified for this offline Lean 4.36 build. Source T36 d91980bdc255e6e50506be147ad9bcb88eb9fcc0. See SourceParts.csv.
-- Modified for co-import with Lean-FunctionSpaces and LintegralTwo on Lean 4.36.0.
-- Based on TauCeti.MeasureTheory.Function.Lp.LIntegralRpow (7ec938b773d6be776a6ab33822632e68a79f1569). Adjusted wave imports and renamed the shared L2 lemma.
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Joint build: use the shared source pinned in vendor/SOURCES.tsv.
public import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import Strauss.Ten.Vendor.TauCompat.Wave436.MeasureTheory.Function.LpSeminorm.Lintegral
