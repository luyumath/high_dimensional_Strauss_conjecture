# Third-party sources

The [Lake manifest](lake-manifest.json) pins Mathlib and the packages it downloads. The additional Lean sources listed below are distributed with this project. The license files and notices in their directories apply to the corresponding upstream work. The authors' original Lean code is covered separately by the [Apache License, Version 2.0](LICENSE), as described in the [README](README.md#license).

## Shared modules

[`vendor/SOURCES.tsv`](vendor/SOURCES.tsv) gives each local file, source URL, revision and SHA-256. The paths under `vendor/` are relative to the Lake source directory specified in [lakefile.toml](lakefile.toml).

| Upstream project at the selected revision | Local source | License and notices |
| --- | --- | --- |
| [SymLean](https://github.com/lean-dojo/SymLean/tree/a31cc8f58f0df9a4a158150fdac14e6b2fc9043b) | [CAS](vendor/CAS) | [License](vendor/SymLean/LICENSE), [notice](vendor/SymLean/NOTICE) |
| [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5937d4df5bc85c1949eb694556b8f5225c31b8e3) | [PDE](vendor/PDE) | [License](vendor/PDEAtlas/LICENSE), [notice](vendor/PDEAtlas/NOTICE) |
| [PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819) | [PaperLib](vendor/PaperLib) | [License](vendor/PaperLib/LICENSE) |
| [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | [TauCeti](vendor/TauCeti) | [License](vendor/TauCeti/LICENSE) |
| [Tau Ceti, wave operator](https://github.com/TauCetiProject/TauCeti/tree/ad6103861cb942a2d428fa5809705027a3c65a73) | [Operator.lean](vendor/TauCeti/Analysis/PDE/Wave/Operator.lean) | [License](vendor/TauCeti-Operator/LICENSE) |

## Local module paths

The [free-wave source list](Strauss/Free/Vendor/SourceParts.csv) and [dimension-ten source list](Strauss/Ten/Vendor/SourceParts.csv) record the upstream components of each module. The `UpstreamBlob` column identifies the original Git blob. Some local files combine several parts. Import paths, namespaces, visibility and compatibility code are adapted to the common Lean toolchain. [Shared.tsv](Checks/Shared.tsv) records where local modules re-export or extend a shared implementation.

| Key | Upstream revision | Local notices |
| --- | --- | --- |
| F | [Lean-FunctionSpaces](https://github.com/mario-ullrich/Lean-FunctionSpaces/tree/9deec9e8707cd63f9074eb4aab6a6837646394c8) | [Free](Strauss/Free/Vendor/Licenses/F/LICENSE), [Ten](Strauss/Ten/Vendor/Licenses/F/LICENSE) |
| P | [PDEAtlas](https://github.com/lean-dojo/PDEAtlas/tree/5937d4df5bc85c1949eb694556b8f5225c31b8e3) | [Free](Strauss/Free/Vendor/Licenses/P/LICENSE) and [notice](Strauss/Free/Vendor/Licenses/P/NOTICE), [Ten](Strauss/Ten/Vendor/Licenses/P/LICENSE) and [notice](Strauss/Ten/Vendor/Licenses/P/NOTICE) |
| S | [SymLean](https://github.com/lean-dojo/SymLean/tree/27d1ee4cf3ecfca6255ab19679a7850be10caa10) | [Free](Strauss/Free/Vendor/Licenses/S/LICENSE) and [notice](Strauss/Free/Vendor/Licenses/S/NOTICE) |
| T | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/bc7cb2e1eadb2c76f818a520eb6957b25df51b1f) | [Free](Strauss/Free/Vendor/Licenses/T/LICENSE), [Ten](Strauss/Ten/Vendor/Licenses/T/LICENSE) |
| T36 | [Tau Ceti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) | [Ten](Strauss/Ten/Vendor/Licenses/T36/LICENSE) |

The [PDEAtlas notice](vendor/PDEAtlas/NOTICE) lists 42 modules outside its general license. None of these modules is bundled here. The measurability argument in [SpatialCast.lean](Strauss/Ten/SpatialCast.lean) uses the second countability of the spatial $L^q$ space and Mathlib's `TopologicalSpace.isOpen_iUnion_countable`.

## Adapted lemmas

The source headers identify the authors, original files and changes. In particular,

- [PowerDifference](Strauss/High/PowerDifference.lean) and [TimeIntegral](Strauss/High/TimeIntegral.lean) cite PaperLib. See its [license](Strauss/High/LICENSE.PaperLib).
- [FlatExponential](Strauss/High/FlatExponential.lean), [RadialCoordinates](Strauss/High/RadialCoordinates.lean) and the PDEAtlas adaptations under [Reuse](Strauss/High/Reuse) retain the PDEAtlas [license](Strauss/High/Reuse/LICENSE.PDEAtlas) and [notice](Strauss/High/Reuse/NOTICE.PDEAtlas).
- [ErrorMultiplier](Strauss/High/ErrorMultiplier.lean), [TimeIntegral](Strauss/High/TimeIntegral.lean) and several files in [Reuse](Strauss/High/Reuse) adapt results from Tau Ceti. See the licenses in [High](Strauss/High/LICENSE.TauCeti) and [Reuse](Strauss/High/Reuse/LICENSE.TauCeti). [PowerBall](Strauss/High/Reuse/PowerBall.lean) also credits Scott Armstrong and Julia Kempe's [DeGiorgi](https://github.com/scottnarmstrong/DeGiorgi/tree/4c1b3077d3782b24065184df4ba59501b2e56fc7) project. See its [license](Strauss/High/Reuse/LICENSE.DeGiorgi).
- [MeanPotential](Strauss/High/Reuse/MeanPotential.lean) includes material from [openai/math](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Analysis/PDE/Concentration/MeanKernel.lean). See its [license](Strauss/High/Reuse/LICENSE.OpenAI).
