# The high-dimensional Strauss problem in Lean 4

**Zheke Zhou and Yu Lu**

This repository contains Lean proofs of three theorems on global solutions of semilinear wave equations. The Cauchy problem is

$$
\partial_t^2 u-\Delta u=W(t,x)|u|^p,\qquad
(u,\partial_t u)(0,x)=\varepsilon(f,g)(x),\qquad x\in\mathbb R^n.
$$

The data $f,g$ are fixed, real-valued functions in $C_c^\infty(\mathbb R^n)$. They need not be radial or have a prescribed sign. In each theorem, $\varepsilon>0$ is sufficiently small.

## Main results

Write $p_{\mathrm{conf}}=1+\frac{4}{n-1}$. The first two theorems take $W=1$. The third allows $W(t,x)=(1+|x|^2)^{-a/2}(1+t)^{-b}$ for any $a,b\ge 0$.

| Theorem | Dimension and power | Conclusion | Lean declaration |
| --- | --- | --- | --- |
| 1.1 | $n\ge 11$, $p>p_{\mathrm{conf}}$ | Infinitely many global weak solutions with the same initial data | [`Strauss.High.weakMany`](Strauss/High/WeakMany.lean) |
| 1.2 | $n=10$, $2\le p\le 3$ | Global existence and uniqueness in the local Duhamel class | [`Strauss.Ten.tenGlobal`](Strauss/Ten/TenGlobal.lean) |
| 1.3 | $n\ge 11$, $p>p_{\mathrm{conf}}$ | Infinitely many global weak solutions with the space-time weight and the local integrability property (1.10) | [`Strauss.High.weightedMany`](Strauss/High/WeightedTheorem.lean) |

In Theorems 1.1 and 1.3, the solutions are pairwise distinct in $L^p$ at time $1$. For zero initial data one can choose nonnegative, nontrivial solutions. The uniqueness statement in Theorem 1.2 applies to solutions of the integral equation in the specified Besov space. The [theorem guide](Checks/Joint.md) gives the norms, the estimates and the precise solution classes.

## Build

Install [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan). From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake build
lake env lean Checks/Joint.lean
```

The first command downloads the Mathlib cache. The [toolchain](lean-toolchain) selects Lean 4.36.0, and [the Lake manifest](lake-manifest.json) pins Mathlib and its dependencies. The initial build needs an internet connection. All additional Lean sources are included here.

The last command applies all three theorems through [`Strauss.lean`](Strauss.lean), checks the common weak formulation and the free propagator, and prints the axioms used by the proofs. To inspect the statements in a Lean file, use

```lean
import Strauss

#check Strauss.High.weakMany
#check Strauss.Ten.tenGlobal
#check Strauss.High.weightedMany
```

## Verify the proofs

For the full check, use Python 3.9 or later. The script uses the standard library.

```sh
python3 Checks/verify.py
```

The script builds the project, runs all four declaration checks and replays the project and bundled modules with the Lean kernel. It writes `.lake/joint/result.json` and detailed logs under `.lake/joint/`. No manuscript files or repository history are required.

The [record for this distribution](Checks/verification.json) includes the source digest, toolchain, dependency revisions, axiom reports and replay counts. The [verification guide](Checks/Joint.md#verification) explains the scope of these checks.

## Source tree

- [`Strauss/Weak`](Strauss/Weak) defines weak solutions, initial traces and spatial support.
- [`Strauss/Free`](Strauss/Free) develops the free propagator and finite propagation.
- [`Strauss/High`](Strauss/High) constructs the families of weak solutions, including the weighted case.
- [`Strauss/Ten`](Strauss/Ten) contains the estimates, fixed point argument and uniqueness proof in dimension ten.
- [`Strauss/Joint`](Strauss/Joint) identifies the operators and solution representatives used in the two arguments.
- [`Checks`](Checks) contains the verification programs and the [guide to the proofs](Checks/Joint.md).

## License

Zheke Zhou and Yu Lu license their original Lean source code (`.lean` files) under the [Apache License, Version 2.0](LICENSE) (SPDX identifier `Apache-2.0`). This grant excludes the paper, its LaTeX sources and figures, and all other non-Lean files.

Third-party code, including material adapted in the Lean proofs, retains its original license and attribution. See [Third-party sources](THIRD_PARTY.md) for the sources, revisions and license notices.
