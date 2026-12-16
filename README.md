# Existence and nonuniqueness of global weak solutions in the high-dimensional Strauss conjecture

**Zheke Zhou**<sup>1</sup> and **Yu Lu**<sup>2,∗</sup>

| Affiliation | Email |
| --- | --- |
| <sup>1</sup> School of Mathematical Sciences, Nanjing Normal University, Nanjing 210023, China | <zhouzk426@163.com> |
| <sup>2</sup> School of Mathematics and Statistics, Shandong University of Technology, Zibo 255049, China | <luyumath@163.com> |

<sup>∗</sup> Yu Lu is the corresponding author.

> **Manuscript and proofs.** [Read the paper (PDF)](paper/xistence%20and%20nonuniqueness%20of%20global%20weak%20solutions%20in%20the%20high-dimensional%20Strauss%20conjecture.pdf) · [Browse the Lean 4 source](lean%20code/) · [Reproduce the verification](lean%20code/README.md#verify-the-proofs)

## Abstract

We study the Cauchy problem for the semilinear wave equation $`\square u=|u|^p`$ with small initial data in high dimensions. For arbitrary fixed real-valued functions $f,g\in C_c^\infty(B(0,R_0))$, we prescribe $`(u,\partial_tu)|_{t=0}=\varepsilon(f,g)`$ with $\varepsilon>0$ sufficiently small. When $n\ge11$ and $p>p_{\mathrm{conf}}=1+\frac{4}{n-1}$, we prove that the same initial data give rise to infinitely many global weak solutions. These solutions are supported in $`|x|\le t+R_0`$ and belong to $C_t(L^p\cap W^{1,q})\cap C_t^1L^q$, where $q=\frac{2p}{p+1}$. For zero initial data, infinitely many of them are nonnegative and nontrivial. For radial initial data, uncountably many of them are nonradial at every positive time. The difficulty in high dimensions is that, even for smooth $u$, the higher derivatives of $`|u|^p`$ required in the energy estimates may fail to exist near the zeros of $u$. Starting with a supersolution $w$ with the prescribed data, we successively add nonnegative corrections in small space-time cylinders. At each step we preserve $`\square w-|w|^p\ge0`$ and reduce the weighted spatial integral of the error by a fixed factor. Absolute summability of the corrections in $C([0,T];L^p)$ yields a global weak solution. This construction also applies to $`\square u=\langle x\rangle^{-a}(1+t)^{-b}|u|^p`$ with $a,b\ge0$. For $n=10$ and $2\le p\le3$, we combine estimates for real powers along coordinate lines with Strichartz estimates to obtain a global energy solution of the unweighted equation and prove uniqueness in a specified class of Duhamel solutions. Together with earlier results, these theorems complete the proof of the existence of global weak solutions for $p>p_S(n)$ in the high-dimensional Strauss conjecture.

## Main theorems

Let $I=[0,\infty)$ and consider the Cauchy problem

```math
\begin{cases}
\partial_t^2u-\Delta u=W(t,x)|u|^p, & (t,x)\in I\times\mathbb{R}^n,\\
u(0,x)=\varepsilon f(x),\quad \partial_tu(0,x)=\varepsilon g(x), & x\in\mathbb{R}^n.
\end{cases}
```

Fix real-valued $f,g\in C_c^\infty(\mathbb{R}^n)$ and choose $R_0>0$ with both supports in $B(0,R_0)$. We impose no sign or symmetry conditions on the data. Each result holds for every $0<\varepsilon<\varepsilon_0$ with a sufficiently small threshold depending on the fixed parameters and data. Write

```math
p_{\mathrm{conf}}=1+\frac{4}{n-1},\qquad q=\frac{2p}{p+1},\qquad \partial=(\partial_t,\nabla_x).
```

Let $V$ be the free wave with initial data $(f,g)$. A global weak solution satisfies the integral identity (1.3) in the paper, with $`W|u|^p`$ in place of $`|u|^p`$ in the weighted case.

**Theorem 1.1 (Existence and nonuniqueness of global weak solutions).** Suppose $n\ge 11$, $p>p_{\mathrm{conf}}$ and $W=1$. There are infinitely many global weak solutions with the same initial data. Each satisfies

```math
\begin{gathered}
u\in C(I;L^p\cap W^{1,q})\cap C^1(I;L^q),\\
\operatorname{supp}u(t,\cdot)\subseteq \overline{B}(0,t+R_0)\qquad(t\ge 0).
\end{gathered}
```

For every $T>0$, the same constant $C_T$ works for the entire family and all admissible $\varepsilon$ in the estimate

```math
\sup_{0\le t\le T}
\left(\|u(t)\|_{L^p}^p+\|\partial(u-\varepsilon V)(t)\|_{L^q}^q\right)
\le C_T\varepsilon^p.
```

If $f=g=0$, all these solutions can be chosen nonnegative and nontrivial.

**Theorem 1.2 (Global existence for general small data in ten dimensions).** Suppose $n=10$, $2\le p\le 3$ and $W=1$. Set

```math
s=\frac{25}{6}-\frac{2}{p-1},\qquad
\frac{1}{\rho_0}=\frac12-\frac{p+1}{10p},\qquad
\rho_1=\frac{10p(p-1)}{p+1}.
```

There is a global energy solution $u$ satisfying (1.3) and the same support bound as in Theorem 1.1. For every $T>0$,

```math
u\in C([0,T];H^{s+1})\cap C^1([0,T];H^s).
```

The global space-time estimate is

```math
\|u\|_{L^p(I;B^s_{\rho_0,2})}
+\|u\|_{L^p(I;B^{1/6}_{\rho_1,2})}
\le C_p\varepsilon\left(\|f\|_{H^{s+1}}+\|g\|_{H^s}\right).
```

Among functions in $L^p_{\mathrm{loc}}(I;B^s_{\rho_0,2}(\mathbb{R}^{10}))$, $u$ is the unique solution of the Duhamel integral equation (5.17).

**Theorem 1.3 (Global weak solutions for the equation with space-time weights).** Suppose $n\ge 11$, $p>p_{\mathrm{conf}}$ and $a,b\ge 0$. Take

```math
W(t,x)=(1+|x|^2)^{-a/2}(1+t)^{-b}.
```

There are infinitely many global weak solutions with the regularity, support and estimate of Theorem 1.1. The threshold $\varepsilon_0$ and the constant $C_T$ may also depend on $a,b$. The solutions can be chosen so that for every $t>0$, every open ball $B\subseteq B(0,t)$ of positive radius and every $\eta>0$,

```math
u(t,\cdot)\notin L^{p+\eta}(B).
```

This is property (1.10). For zero initial data, the solutions can again be chosen nonnegative and nontrivial.

## Lean formalization

The [Lean 4 project](lean%20code/) contains proofs of the three main theorems. The [theorem guide](lean%20code/Checks/Joint.md) relates the mathematical statements to their formal counterparts.

| Result | Lean declaration |
| --- | --- |
| Theorem 1.1 · Global weak solutions | [`Strauss.High.weakMany`](lean%20code/Strauss/High/WeakMany.lean) |
| Theorem 1.2 · Ten-dimensional energy solution | [`Strauss.Ten.tenGlobal`](lean%20code/Strauss/Ten/TenGlobal.lean) |
| Theorem 1.3 · Space-time weights | [`Strauss.High.weightedMany`](lean%20code/Strauss/High/WeightedTheorem.lean) |

With [Git](https://git-scm.com/) and [Elan](https://github.com/leanprover/elan) installed, run the following commands from the repository root.

```sh
cd "lean code"
lake exe cache get
lake build
lake env lean Checks/Joint.lean
```

For a full check, run `python3 Checks/verify.py` in the same directory with Python 3.9 or later. See the [build and verification instructions](lean%20code/README.md), the [verification record](lean%20code/Checks/verification.json) and the [license terms for the Lean sources](lean%20code/README.md#license).

## Declaration on the use of artificial intelligence

We used ChatGPT and Codex (OpenAI) to help work through the mathematical arguments and derive the estimates. We also used them to revise the proofs, prepare the English version of the manuscript, and formalize the three main theorems in Lean 4.

The authors take full responsibility for the contents of this manuscript. We welcome comments on the proofs and on the correspondence between the statements of the main theorems in the paper and their formal counterparts in Lean 4.
