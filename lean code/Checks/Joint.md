# A guide to the three theorems

The theorem and equation numbers follow the proof manuscript. [Joint.lean](Joint.lean) imports [Strauss](../Strauss.lean) and applies all three theorems. The names `unweighted`, `ten` and `weighted` in that file are checks of the public declarations.

## Common notation

[Space](../Strauss/Space.lean) uses real Euclidean space and Lebesgue measure. Write $I=[0,\infty)$, $\square=\partial_t^2-\Delta$, and $\partial=(\partial_t,\nabla_x)$. Let $f,g\in C_c^\infty(\mathbb R^n;\mathbb R)$ and $V$ be the free wave with data $(f,g)$. The nonlinear problem has initial data $(\varepsilon f,\varepsilon g)$.

For a locally $L^p$ representative $u$, the weak identity (1.3) is

$$
\int_I\int_{\mathbb R^n}\bigl(u\square\psi-W|u|^p\psi\bigr)\,dx\,dt
=\varepsilon\int_{\mathbb R^n}\bigl(g\psi(0)-f\partial_t\psi(0)\bigr)\,dx .
$$

[`WeakSolution`](../Strauss/Weak/Basic.lean) uses smooth, compactly supported test functions on space-time. Restriction to $I$ allows both $\psi(0)$ and $\partial_t\psi(0)$ to be nonzero. In [Joint/Test](../Strauss/Joint/Test.lean), `testDt_eq_dt` and `testBox_eq_wave` identify the time derivative and the wave operator in the two formulations. The spatial calculation uses the coordinate formula for the Laplacian on each smooth slice.

## Theorem 1.1. Global weak solutions

[`Strauss.High.weakMany`](../Strauss/High/WeakMany.lean) takes $n\ge 11$, $p>1+\frac{4}{n-1}$ and $W=1$. Fix $R>0$ with both initial supports in $B(0,R)$. Write $q=\frac{2p}{p+1}$.

The theorem gives $\varepsilon_0>0$ and a function $K$ with $K(T)>0$ for $T>0$. For every $0<\varepsilon<\varepsilon_0$ it gives a sequence $(u_j)_{j\in\mathbb N}$. Each member satisfies (1.3) and

$$
u_j\in C(I;L^p\cap W^{1,q})\cap C^1(I;L^q),\quad
\operatorname{supp}u_j(t)\subseteq\overline B(0,R+t).
$$

The initial position and velocity are $\varepsilon f$ and $\varepsilon g$. [Solution curves](../Strauss/Weak/Curve.lean) record the two spatial representatives, the weak gradient and the time derivative. [Spatial traces](../Strauss/Weak/SpatialTrace.lean) identify the spatial derivatives. The support assertion holds at each time, up to spatial null sets. At time zero the derivative is taken from the right.

For each $T>0$ the same $K(T)$ works for every $j$ and every admissible $\varepsilon$ in (1.6),

$$
\sup_{0\le t\le T}
\left(\|u_j(t)\|_{L^p}^p+\|\partial(u_j-\varepsilon V)(t)\|_{L^q}^q\right)
\le K(T)\varepsilon^p .
$$

[Joint/Comparison](../Strauss/Joint/Comparison.lean) proves pointwise equality of the comparison wave and `Free.realWave` before differentiation. It also identifies the $L^2$ propagator, with angular frequency $2\pi\eta$ and sine multiplier $t$ at zero frequency. [Joint/Bound](../Strauss/Joint/Bound.lean) uses continuity on $[0,T]$ to bound the expression at any individual time by the supremum.

For the construction, start with the [initial supersolution](../Strauss/High/StartAssembly.lean), then follow the [local corrections](../Strauss/High/Reduction.lean), [iteration](../Strauss/High/CorrectionSequence.lean) and [passage to the weak equation](../Strauss/High/WeakSequence.lean). The [separation argument](../Strauss/High/Separation.lean) proves that distinct indices have positive $L^p$ distance at $t=1$ and give distinct space-time equivalence classes. When $f=g=0$, each solution can be chosen nonnegative at every time and nonzero at some time.

## Theorem 1.2. Global solutions in dimension ten

[`Strauss.Ten.tenGlobal`](../Strauss/Ten/TenGlobal.lean) assumes $n=10$, $2\le p\le 3$ and $W=1$. The [indices](../Strauss/Ten/Indices.lean) are

$$
s=\frac{25}{6}-\frac{2}{p-1},\quad
\frac{1}{\rho_0}=\frac12-\frac{p+1}{10p},\quad
\rho_1=\frac{10p(p-1)}{p+1}.
$$

The constant $C_p$ is fixed before $f,g$. The smallness threshold for $\varepsilon$ may depend on those data. For every $T>0$ the solution satisfies

$$
u\in C([0,T];H^{s+1})\cap C^1([0,T];H^s)
$$

and the global bound

$$
\|u\|_{L^p(I;B^s_{\rho_0,2})}
+\|u\|_{L^p(I;B^{1/6}_{\rho_1,2})}
\le C_p\varepsilon\bigl(\|f\|_{H^{s+1}}+\|g\|_{H^s}\bigr).
$$

- [ForwardSolution](../Strauss/Ten/ForwardSolution.lean) relates the real field $u$ to the position and velocity curves in the Fourier representation. [Joint/Weak](../Strauss/Joint/Weak.lean) proves (1.3) for this very $u$. [SolutionSpaces](../Strauss/Ten/SolutionSpaces.lean) gives the two Bochner representatives of the same position curve.
- The [power estimate](../Strauss/Ten/PowerProduct.lean), [free estimates](../Strauss/Ten/FreeStrichartz.lean) and [Duhamel traces](../Strauss/Ten/DuhamelTrace.lean) enter the [fixed point argument](../Strauss/Ten/TenFixed.lean). [TenBall](../Strauss/Ten/TenBall.lean) proves that the ball defined by the stronger norm is closed and complete for the metric used in the contraction.
- [SpatialCast](../Strauss/Ten/SpatialCast.lean) proves strong measurability of the spatial section as an $L^q$-valued map for finite exponent. Its distance to each fixed element is measurable. Second countability gives a countable subcover by balls inside any open set, so the inverse image of that set is measurable.
- [`localIntegralPath_iff`](../Strauss/Ten/LocalSpaces.lean) characterizes the real solutions of the Duhamel equation in $L^p_{\mathrm{loc}}(I;B^s_{\rho_0,2})$. [LocalUnique](../Strauss/Ten/LocalUnique.lean) and [RealUnique](../Strauss/Ten/RealUnique.lean) compare solutions throughout this class, without a smallness assumption on a competing solution. Uniqueness among arbitrary distributional solutions is outside this statement.
- If the initial supports lie in $B(0,R)$, the solution vanishes almost everywhere outside the closed ball of radius $R+t$ at each $t\ge 0$. [TimeExtension](../Strauss/Ten/TimeExtension.lean) uses the opposite initial velocity for negative time and matches both traces at zero.

[Joint.lean](Joint.lean) also checks $p=2$, $p=\frac{19}{7}$ and $p=3$. The middle value gives the integer index $s=3$.

## Theorem 1.3. Space-time weights

[`Strauss.High.weightedMany`](../Strauss/High/WeightedTheorem.lean) uses the same dimension, powers and support condition as Theorem 1.1. Fix $a,b\ge 0$ and take [the weight](../Strauss/Weak/Weights.lean)

$$
W(t,x)=(1+|x|^2)^{-a/2}(1+t)^{-b}.
$$

The threshold and bound may depend on $a,b$. The [weighted iteration](../Strauss/High/WeightedIteration.lean) and [construction from supersolutions](../Strauss/High/WeightedFromStart.lean) give the sequence with the same regularity, support, initial traces, separation and estimate as above. The [local mass bound](../Strauss/High/LocalMass.lean) and [divergence argument](../Strauss/High/Divergence.lean) yield (1.10) for this sequence. At every $t>0$, for every open ball $B$ of positive radius contained in $B(0,t)$ and every $\eta>0$,

$$
u_j(t,\cdot)\notin L^{p+\eta}(B).
$$

[`ExactLp`](../Strauss/High/ExactLp.lean) takes these quantifiers in order on the same representative, including at individual positive times.

## Verification

Run `python3 Checks/verify.py` from the project root. The script uses the pinned dependencies and checks the following files.

| File | Purpose |
| --- | --- |
| [Check.lean](../Check.lean) | The space-time measure and the exponents |
| [High.lean](High.lean) | High-dimensional estimates, the strict inequality and applications in dimension eleven |
| [Ten.lean](Ten.lean) | Declarations in the ten-dimensional argument |
| [Joint.lean](Joint.lean) | Applications through one import and comparisons of the two formulations |

[verify.py](verify.py) reads every `#print axioms` report in these files. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. A fresh `.lake/joint/result.json` is written only after the checks and replay succeed. The summary includes a digest of the source and build inputs, the toolchain and the dependency revisions.

[replay.py](replay.py) checks that all project and bundled library modules are reachable from `Strauss`. [Kernel.lean](Kernel.lean) imports Lean and the locked upstream dependencies, then invokes `Lean.Kernel.Environment.replay` on each module in dependency order. It rejects additional axioms and incompatible duplicate declarations. The kernel skips unsafe and partial runtime code in accordance with [Lean's replay procedure](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Replay.lean#L176).

[ReplayOne.lean](ReplayOne.lean) separately checks the entry point, the three theorem modules, the joint modules and modules with shared theorem names or runtime declarations. It calls [`replayFromImports`](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanChecker.lean#L17). To add this separate pass for every module, run `python3 Checks/verify.py --isolated-all`.

The per-module results and hashes are in `.lake/joint/replay/records.tsv`. File hashes for compiled modules can vary between platforms. The check relies on Lean's kernel and the imported declarations of the pinned upstream libraries.
