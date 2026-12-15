# Diagonal Padé approximants of bounded semigroups and conditional Schauder bases

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25173368.svg)](https://doi.org/10.5281/zenodo.25173368)

Author: Dmitry Serikov (dmitry.serikoff@gmail.com) · Repository: https://github.com/dimaq12/semigroup-pade-schauder-lean · Zenodo DOI: [10.5281/zenodo.25173368](https://doi.org/10.5281/zenodo.25173368) (all versions: [10.5281/zenodo.25173367](https://doi.org/10.5281/zenodo.25173367))

Lean 4 formalisation accompanying the paper
[*Instability of diagonal Padé approximants of bounded semigroups and non-generation on conditional Schauder bases*](paper/semigroup_pade_schauder.pdf).

Let $(e^{-tA})_{t \ge 0}$ be a bounded $C_0$-semigroup with generator $-A$ on a Hilbert space $H$,
and let $r_{[m,n]} = P_{m,n}/Q_{m,n}$ be the $(m,n)$ Padé approximant to $e^{-z}$. Lorist, Meyries
and Veraar showed that the Crank–Nicolson scheme $r_{[1,1]}$ is unstable in operator norm. (They
write semigroups as $e^{tA}$; we follow the convention $e^{-tA}$ of Gomilko and Tomilov.) We show
that every diagonal approximant $r_{[p,p]}$, $p \ge 1$, is unstable: $(-1)^p r_{[p,p]}(z) = 1 - 2p(p+1)/z + o(z^{-1})$ as $z \to \infty$, and the finite-dimensional bases of Lorist, Meyries and
Veraar give generators with uniformly bounded semigroups for which $r_{[p,p]}(hA)^m$ is not
uniformly bounded. For subdiagonal approximants $r_{[n,n+k]}$ we prove the Padé–Wronskian identity
for all orders. Finally we answer a question of Zwart: for a conditional Schauder basis
$(e_n)_{n \ge 1}$ of a complex Banach space $X$, the diagonal operators with eigenvalues
$-1 \pm i y_k$, $y_1 = 1$, $y_{k+1} = y_k^2 + 1$, do not generate $C_0$-semigroups (window variation
criterion). The library also contains the bounded linear map $f\mapsto f(A)$ of the $\mathcal B$-calculus for
contraction semigroups on Hilbert spaces (its multiplicativity is not formalised).

## Main results

| Result | Lean declaration |
|---|---|
| asymptotics $(-1)^p r_{[p,p]}(z) = 1 - 2p(p+1)/z + o(z^{-1})$ | `CogeneratorAndDiagonalPade.hasDerivAt_padeR` |
| $r_{[p,p]}(\tau_m A_n)^m$ grows | `DiagonalPadeInstabilityAndHorocycleBarrier.padeOp_towerGen_pow_eventually_ge` |
| unbounded growth for all $p \ge 1$ across finite-dimensional Hilbert blocks | `DiagonalPadeInstabilityAndHorocycleBarrier.diagonal_pade_unbounded_all_orders_hilbert` |
| Padé–Wronskian identity | `SubdiagonalPadeWronskian.SubPadeComplete.pade_wronskian_normalized` |
| defect on $i\mathbb R$, $k = 1,2,3$ | `SubdiagonalPadeAllOrders.imag_axis_third_subdiag` |
| Zwart's question | `HorocycleConditionalBasis.zwart_no_C0_semigroup_schauder` |
| window variation criterion | `HorocycleConditionalBasis.window_criterion_iff` |
| $\mathcal B$-calculus bound | `PlancherelBesovBridge.norm_bCalculus_besovGenerator_le` |
| on $\ell^2$, diagonal symbols $\lambda_k$ with $\operatorname{Re}\lambda_k \ge 0$ instantiate the abstract Riesz-form wrapper `HilbertBesovGenerator` (constant $1$, sup-norm bound only), whose operator is multiplication by $f(1 + \lambda_k)$ for $f$ bounded on $\mathbb C_+$; this is not the integral calculus `PlancherelBesovBridge.besovGenerator` | `AnalyticBesovCalculus.HilbertBesovGenerator.bCalculus_diagonal_apply_of_accretive` |
| the Besov class is closed under products and dilations; $\|fg\|_{\mathcal B} \le \|f\|_{\mathcal B}\|g\|_{\mathcal B}$, $\|f(t\,\cdot)\|_{\mathcal B} = \|f\|_{\mathcal B}$ | `AnalyticBesovCalculus.bNorm_mul_le` |
| $\mathcal B$-calculus maps $(z+\lambda)^{-1}$ to the resolvent ($\operatorname{Re}\lambda > 0$, contraction semigroups) | `BesovRationalReproducingAndInfinitePade.bCalculus_besovGenerator_inv_add` |
| same for $c_0 + \sum_j c_j (z+\lambda_j)^{-1}$ | `BesovRationalReproducingAndInfinitePade.bCalculus_besovGenerator_simpleRational` |
| block-diagonal $\ell^2$-direct sum $C_0$-semigroup $\bigoplus_i e^{tG_i}$ (uniformly bounded) and blockwise Padé operators $\bigoplus_i r_{[p,p]}(-p(p+1) G_i)$ that fail power-boundedness for every $p \ge 1$ (the unbounded calculus $r_{[p,p]}(hA)$ is paper-level) | `BesovRationalReproducingAndInfinitePade.single_hilbert_semigroup_diagonal_pade_unbounded_all_orders` |

All names are in the namespace `OperatorTheoryNotes`; the first component is the module, followed
by the inner namespace where there is one. The appendix of the paper states precisely which steps
are formalised. The reproducing identity of the $\mathcal B$-calculus is formalised for rational
functions with simple poles in the open left half-plane (contraction semigroups); for general
functions in the Besov algebra it is not formalised. For the single semigroup above, the
identification of its generator with the closed direct sum of the blocks is proved in the paper.

*Module names.* `HorocycleConditionalBasis` and `DiagonalPadeInstabilityAndHorocycleBarrier`
keep their original file names. "Horocycle" refers to the eigenvalues $-1 + i y_k$, which lie on the
line $\operatorname{Re} z = -1$ (a horocycle of the left half-plane); the corresponding discrete
translation model is governed by the window variation criterion. "Barrier" refers to the lower
bound for the powers $r_{[p,p]}(hA)^m$.

## Building

The library uses Lean `leanprover/lean4:v4.36.0` and Mathlib (`v4.36.0`, pinned in `lake-manifest.json`).

```
lake exe cache get && lake build
```

The axiom audit prints the axioms of every public theorem and definition of the library:

```
lake env lean AxiomAudit.lean
```

All 799 entries depend at most on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`; there is no `sorry` and no use of `native_decide` (`Lean.ofReduceBool`).

## Contents

| Path | Description |
|---|---|
| `OperatorTheoryNotes/` | Lean 4 library, 11 modules (namespace `OperatorTheoryNotes`) |
| `OperatorTheoryNotes.lean` | root file importing all modules |
| `AxiomAudit.lean` | `#print axioms` for every public declaration |
| `paper/semigroup_pade_schauder.tex`, `.pdf` | the paper (with `refs_34.bib`, `extra_refs_34.bib`) |

The modules are the minimal set closed under `import` containing the modules cited in the
paper.

## License

Apache License 2.0, see `LICENSE`.
