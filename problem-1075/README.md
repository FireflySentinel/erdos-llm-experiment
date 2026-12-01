# Counterexamples to Erdős Problem 1075

Lean 4 formalization of counterexamples to
[Erdős Problem #1075](https://www.erdosproblems.com/1075) for every $r\ge 5$.

## The problem and the result

Erdős conjectured that for every fixed $r\ge3$ there is a constant $c_r>r^{-r}$ such that, for
every $\varepsilon>0$, every sufficiently large $r$-uniform hypergraph on $n$ vertices with at
least $(1+\varepsilon)(n/r)^r$ edges contains a subgraph on $m$ vertices with at least $c_rm^r$
edges, where $m=m(n)\to\infty$ (Erdős, *Extremal problems on graphs and hypergraphs*, 1974,
p. 80). Erdős had proved the corresponding statement with $c_r=r^{-r}$ for hypergraphs with at
least $\varepsilon n^r$ edges.

This repository proves that the conjecture fails for every $r\ge5$. For every $r\ge5$ and every
$\gamma>r^{-r}$ there are $\varepsilon>0$ and arbitrarily large $r$-uniform hypergraphs $H$ with
$e(H)\ge(1+\varepsilon)(v(H)/r)^r$ in which every nonempty vertex set $S$ spans fewer than
$\gamma|S|^r$ edges. Taking $r^{-r}<\gamma<c_r$ rules out every $c_r>r^{-r}$. The cases $r=3$ and
$r=4$ are not addressed.

The paper is [hexagon:2611.01428](https://hexagonmath.org/2611.01428) (Qiyuan Gu,
*Counterexamples to Erdős Problem 1075*); earlier versions are in the Zenodo record
[10.5281/zenodo.22667633](https://doi.org/10.5281/zenodo.22667633).

## Statements

[`Challenge.lean`](Challenge.lean) states the results using Mathlib only. An $r$-uniform
hypergraph on `Fin n` is a `Finset (Finset (Fin n))` all of whose members have `r` elements, and
the subgraph induced by `S` has the edges `H.filter (fun e => e ⊆ S)`.

| Declaration | Statement |
|---|---|
| `Erdos1075.counterexamples_of_five_le` | for $r\ge5$ and $\gamma>1/r^r$: some $\varepsilon>0$ and, for every $N_0$, some $N\ge N_0$ and an $r$-uniform $H$ on `Fin N` with $e(H)\ge(1+\varepsilon)(N/r)^r$ and $e(H[S])<\gamma\lvert S\rvert^r$ for all nonempty $S$ |
| `Erdos1075.not_erdos_1075_of_five_le` | for each $r\ge5$, the assertion of Problem 1075 at uniformity $r$ is false |
| `Erdos1075.not_erdos_1075` | the assertion of Problem 1075 for all $r\ge3$ is false |

The statement negated in `not_erdos_1075` is `Erdos1075.erdos_1075` of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/83397bad317ac2cf180ffd418f791b8613d1a78f/FormalConjectures/ErdosProblems/1075.lean),
with its `H.IsUniform r` and `H.hypergraphInduce S` replaced by their definitions. As there,
$m(n)\to\infty$ is expressed by a function `m : ℕ → ℕ` with `Tendsto m atTop atTop`, chosen after
$\varepsilon$, and the subgraph has exactly `m n` vertices.

[`Solution.lean`](Solution.lean) proves the three statements from the development in
[`Erdos1075/`](Erdos1075). [`comparator.json`](comparator.json) lists them for
[Comparator](https://github.com/leanprover/comparator) with the axioms `propext`, `Quot.sound` and
`Classical.choice`.

## Proof outline

Write $\lambda(G)=\max_x\sum_{e\in E(G)}\prod_{v\in e}x_v$ over probability vectors $x$ for the
Lagrangian of a hypergraph $G$, without the factor $r!$.

| Step | Lean source |
|---|---|
| Explicit 5-uniform hypergraphs $G_n$ = `cycleGraph (finRotate n)` on $2n+7$ vertices | [Construction.lean](Erdos1075/Construction.lean) |
| Integer class sizes summing to $30n$ at which $P_{G_n}$ equals $(1+\varepsilon_n)(30n/5)^5$, $\varepsilon_n=1/(4(3n)^3)$, and their lift to uniformity $5+q$ | [Witness.lean](Erdos1075/Witness.lean), [LiftedWitness.lean](Erdos1075/LiftedWitness.lean) |
| Quantitative cubic path loss | [Cubic.lean](Erdos1075/Cubic.lean), `path_cubic_bound` |
| Degree-5 open-path upper bound | [Path.lean](Erdos1075/Path.lean), `path_bound` |
| Cycle upper bound $\lambda(G_n)\le5^{-5}+1/(4!\,n)$ | [CycleBound.lean](Erdos1075/CycleBound.lean), `cycle_upper_bound` |
| Lifting to uniformity $5+q$ by adjoining $q$ common vertices to every edge | [Suspension.lean](Erdos1075/Suspension.lean), `suspension_bound` |
| Blow-ups: a Lagrangian bound on every sub-weighting yields arbitrarily large dense hypergraphs with no dense induced subgraph | [Counterexamples.lean](Erdos1075/Counterexamples.lean), `arbitrarily_large_blowups` |
| All quantifiers combined | [Main.lean](Erdos1075/Main.lean), `erdos1075_counterexamples` |

Given $\gamma>r^{-r}$ with $r=5+q$, `counterexamples_five_add` chooses $n$ so that the lifted
cycle bound $5^5(5^{-5}+1/(4!\,n))/r^r$ is below $\gamma$, and blows up the lifted $G_n$ with
the lifted class sizes scaled by $N_0+1$. The blow-up has $(1+\varepsilon_n)(N/r)^r$ edges, while
every nonempty induced subgraph on $S$ has at most $\lambda\lvert S\rvert^r<\gamma\lvert S\rvert^r$
edges, where $\lambda$ is the lifted Lagrangian bound.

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

GPT-6 Astra proposed the construction and the Lagrangian bounds and generated the Lean
formalization. Qiyuan Gu completed the paper and is responsible for the content. Claude
Opus 5.5 ported the development from Lean `v4.33.0` to `v4.35.0` and the module system (module
headers and one renamed Mathlib lemma) and wrote `Challenge.lean`, `Solution.lean`,
`comparator.json`, `formalization.yaml` and this README.

## License

Apache License 2.0; see [LICENSE](../LICENSE).
