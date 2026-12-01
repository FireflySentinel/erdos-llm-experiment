# Dense critical graphs and Erdős Problem #917

Lean 4 formalization of a construction of dense $k$-critical graphs for every $k\ge8$, and its
consequences for [Erdős Problem #917](https://www.erdosproblems.com/917).

## The problem and the result

A graph is $k$-critical if it has chromatic number $k$ and every proper subgraph is
$(k-1)$-colourable. Let $f_k(n)$ be the largest number of edges of a $k$-critical graph on $n$
vertices. Erdős (*Problems and results in chromatic graph theory*, 1969, p. 28) asked whether,
for fixed $k\ge6$,
$$f_k(n)\sim\frac12\left(1-\frac1{\lfloor k/3\rfloor}\right)n^2 .$$
Dirac's construction for $k=6$ and its generalisation by Erdős give this coefficient when
$3\mid k$. When $3\nmid k$ the formula fails, by the constructions of Toft (1970) and Stiebitz
(1987); in the notation of Luo, Ma and Yang (2023), Toft's coefficients are
$b_k=\frac12-\frac3{2k-\delta_k}$ with $\delta_k=0,\,8/7,\,44/23$ for $k\equiv0,1,2\pmod 3$.

This repository proves, for every $k\ge8$, that there are $k$-critical graphs $G_s$ with
$|V(G_s)|\to\infty$ and
$$\frac{e(G_s)}{|V(G_s)|^2}\longrightarrow c_k=
\begin{cases}\dfrac{k-4}{2(k-2)},&k\text{ even},\\[4pt]\dfrac{k-5}{2(k-3)},&k\text{ odd},\end{cases}$$
so that $\limsup_n f_k(n)/n^2\ge c_k$. For every $k\ge8$ with $k\ne9$, $c_k$ exceeds both
Toft's coefficient $b_k$ and Erdős's coefficient $\frac12(1-1/\lfloor k/3\rfloor)$. Hence the
formula fails for every $k\ge12$ divisible by three, the case left open by the earlier
constructions; the smallest is $k=12$, with $c_{12}=2/5>3/8$. At $k=9$ all three coefficients
equal $1/3$. The cases $k=6$ and $k=9$ are not addressed.

The paper is Qiyuan Gu, *Dense critical graphs from saturated graphs*,
[10.5281/zenodo.22569201](https://doi.org/10.5281/zenodo.22569201).

## Statements

[`Challenge.lean`](Challenge.lean) states the results using Mathlib only.

| Declaration | Statement |
|---|---|
| `Erdos917.exists_critical_graphs_density` | Theorem 1: for $k\ge8$, $k$-critical graphs on `Fin (N s)` with `N s → ∞` and edge density tending to $c_k$ |
| `Erdos917.constructionDensity_le_limsup` | for $k\ge8$, $c_k\le\limsup_n f_k(n)/n^2$ |
| `Erdos917.coefficient_comparisons` | Corollary 2: for $k\ge8$, $k\ne9$, $b_k<c_k$, $\frac12(1-1/\lfloor k/3\rfloor)<c_k$, and $f_k(n)\not\sim\frac12(1-1/\lfloor k/3\rfloor)n^2$ |
| `Erdos917.not_asymptotic_three_dvd` | the formula does not hold for all $k\ge6$ with $3\mid k$ |
| `Erdos917.edgeCritical_extremal` | the limsup bound and, for $k\ne9$, the failure of the formula, for the edge-deletion extremal function `fk` |

`IsCritical G k` says that `G.chromaticNumber = k` and that every proper subgraph
`Q : G.Subgraph`, `Q ≠ ⊤`, is `(k-1)`-colourable; `f k n` is the supremum of the edge counts of
such graphs on `Fin n` (zero if there are none). The wording of Problem 917 defines criticality by
edge deletion, which allows isolated vertices; `IsEdgeCritical` and `fk` capture that convention,
and `f k n ≤ fk k n`.

`not_asymptotic_three_dvd` is the negation of `erdos_917.variants.three_dvd` in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/f14f9106abe9e88d45ba81c98f9e20c6d023992c/FormalConjectures/ErdosProblems/917.lean),
with Formal Conjectures' notion of a $k$-critical graph (chromatic number $k$, and deleting any
vertex or any edge lowers it) replaced by `IsCritical`. For finite graphs the two notions agree;
this equivalence is not formalized here.

[`Solution.lean`](Solution.lean) proves the statements from the development in
[`Erdos917/`](Erdos917). [`comparator.json`](comparator.json) lists them for
[Comparator](https://github.com/leanprover/comparator) with the axioms `propext`, `Quot.sound` and
`Classical.choice`.

## Proof outline

For even $k=2t+2$ the construction combines $t$ copies of Pegden's colouring module, joining their
active sets by an almost complete $t$-partite graph whose missing edges are prescribed by a
$K_t$-saturated graph of small maximum degree. Odd $k$ follow by adding a vertex joined to
everything.

| Step | Lean source |
|---|---|
| Colouring module for any palette of at least three colours | [Module.lean](Erdos917/General/Module.lean) |
| Criticality, order and edge bounds of the assembled graphs | [Conversion.lean](Erdos917/General/Conversion.lean), [EdgeCount.lean](Erdos917/General/EdgeCount.lean) |
| Saturated graphs over finite fields, including the triangle-free case, with saturation and exact maximum degree | [PrimePowerModel.lean](Erdos917/General/PrimePowerModel.lean) (`exists_prime_power_exact_model`), [TriangleModel.lean](Erdos917/General/TriangleModel.lean) |
| Theorem 1 | [Main.lean](Erdos917/General/Main.lean), `dense_critical_graphs` |
| Coefficient comparisons and Corollary 2 | [Comparisons.lean](Erdos917/General/Comparisons.lean), `corollary_two` |

The paper cites Theorem 7 of Alon, Erdős, Holzman and Krivelevich (1996) for the saturated
graphs; the Lean development constructs them directly and does not depend on that theorem.
[Definitions.lean](Erdos917/Definitions.lean) contains `IsCritical`, `IsEdgeCritical`,
`edgeCount` and `fk`; the plane geometry over finite fields is in
[Geometry.lean](Erdos917/Geometry.lean).

## Build and check

The project uses Lean `v4.35.0` and Mathlib `v4.35.0`. With
[Elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

`lake comparator` needs Linux and `bwrap`. Every Lean source file uses the Lean module system.

## Production and AI use

GPT-6 Astra proposed the construction of critical graphs and the density estimates and generated
the Lean formalization. Qiyuan Gu completed the paper and is responsible for the content. Claude
Opus 5.5 ported the development from Lean `v4.33.0` to `v4.35.0` and the module system (module
headers and the removal of `private` from eleven auxiliary definitions) and wrote
`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml` and this README.

## License

Apache License 2.0; see [LICENSE](../LICENSE).
