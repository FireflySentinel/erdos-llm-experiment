module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Dense critical graphs and Erdős Problem 917

A graph `G` is `k`-critical if its chromatic number is `k` and every proper subgraph of `G` is
`(k - 1)`-colourable. Let `f_k(n)` be the largest number of edges of a `k`-critical graph on `n`
vertices. Erdős (*Problems and results in chromatic graph theory*, 1969, p. 28; Problem 917 at
erdosproblems.com) asked whether, for fixed `k ≥ 6`,
`f_k(n) ~ (1/2)(1 - 1/⌊k/3⌋) n²`.

For `k ≢ 0 (mod 3)` this formula was already known to fail, by the constructions of Toft (1970)
and Stiebitz (1987). In the notation of Luo, Ma and Yang (2023), Toft's coefficients are
`b_k = 1/2 - 3/(2k - δ_k)` with `δ_k = 0, 8/7, 44/23` for `k ≡ 0, 1, 2 (mod 3)`; they exceed
`(1/2)(1 - 1/⌊k/3⌋)` when `3 ∤ k` and equal it when `3 ∣ k`.

This file states, for every `k ≥ 8`:

* `Erdos917.exists_critical_graphs_density`: there are `k`-critical graphs `G_s` with
  `|V(G_s)| → ∞` and `e(G_s) / |V(G_s)|² → c_k`, where `c_k = (k - 4)/(2(k - 2))` for even `k`
  and `c_k = (k - 5)/(2(k - 3))` for odd `k`;
* `Erdos917.constructionDensity_le_limsup`: `limsup_{n → ∞} f_k(n) / n² ≥ c_k`;
* `Erdos917.coefficient_comparisons`: for `k ≠ 9`, `c_k` exceeds Toft's coefficient `b_k` and
  Erdős's coefficient `(1/2)(1 - 1/⌊k/3⌋)`, and the asymptotic formula of Problem 917 fails;
* `Erdos917.not_asymptotic_three_dvd`: the formula fails for some `k ≥ 6` with `3 ∣ k`
  (for every such `k ≥ 12`, by the previous item);
* `Erdos917.edgeCritical_extremal`: the limsup bound and, for `k ≠ 9`, the failure of the
  formula, for the extremal function `fk` defined with the edge-deletion notion of criticality
  in the wording of Problem 917.

At `k = 9` all three coefficients equal `1/3`. The cases `k = 6` and `k = 9` of the formula are
not addressed.
-/

namespace Erdos917

open Filter Topology

/-- `G` is `k`-critical: its chromatic number is exactly `k`, and every proper subgraph `Q` of
`G` (a subgraph `Q ≠ ⊤`, i.e. one missing at least one vertex or at least one edge of `G`),
viewed as a graph on its own vertex set, is `(k - 1)`-colourable. -/
def IsCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧ ∀ Q : G.Subgraph,Q ≠ ⊤ → Q.coe.Colorable (k-1)

/-- `f k n` is `f_k(n)`, the largest number of edges of a `k`-critical graph on the vertex set
`Fin n`. The set of such edge counts is finite, so the supremum is a maximum when the set is
nonempty; if there is no `k`-critical graph on `n` vertices the value is `0`. -/
noncomputable def f (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsCritical G k ∧ G.edgeSet.ncard = m}

/-- Edge-deletion criticality, as in the wording of Problem 917: the chromatic number of `G` is
exactly `k`, and deleting any single edge leaves a `(k - 1)`-colourable graph. Unlike
`IsCritical`, this allows isolated vertices. -/
def IsEdgeCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.chromaticNumber = k ∧
    ∀ u v, G.Adj u v → (G.deleteEdges {s(u, v)}).Colorable (k - 1)

/-- The number of edges of `G`. -/
noncomputable def edgeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card G.edgeSet

/-- `fk k n` is the largest number of edges of an edge-critical graph (`IsEdgeCritical`) with
chromatic number `k` on the vertex set `Fin n`, and `0` if there is none. Since `k`-critical
graphs are edge-critical, `f k n ≤ fk k n`. -/
noncomputable def fk (k n : ℕ) : ℕ :=
  sSup (edgeCount '' {G : SimpleGraph (Fin n) | IsEdgeCritical G k})

/-- The limiting edge density `c_k` of the construction: `(k - 4)/(2(k - 2))` for even `k` and
`(k - 5)/(2(k - 3))` for odd `k`. -/
noncomputable def constructionDensity (k : ℕ) : ℝ :=
  if Even k then ((k : ℝ)-4)/(2*((k : ℝ)-2))
  else ((k : ℝ)-5)/(2*((k : ℝ)-3))

/-- Erdős's conjectured coefficient `(1/2)(1 - 1/⌊k/3⌋)`. -/
noncomputable def erdosCoefficient (k : ℕ) : ℝ :=
  1/2*(1-1/((k/3 : ℕ) : ℝ))

/-- The correction `δ_k` in Toft's coefficient: `0`, `8/7`, `44/23` for
`k ≡ 0, 1, 2 (mod 3)`. -/
noncomputable def toftDelta (k : ℕ) : ℝ :=
  if k%3 = 0 then 0 else if k%3 = 1 then 8/7 else 44/23

/-- Toft's coefficient `b_k = 1/2 - 3/(2k - δ_k)`, in the notation of Luo, Ma and Yang (2023). -/
noncomputable def toftCoefficient (k : ℕ) : ℝ :=
  1/2-3/(2*k-toftDelta k)

/-- **Theorem 1.** For every `k ≥ 8` there are `k`-critical graphs `G s` on `Fin (N s)` with
`N s → ∞` and edge density `e(G s) / (N s)²` tending to `c_k`. -/
theorem exists_critical_graphs_density (k : ℕ) (hk : 8 ≤ k) :
    ∃ (N : ℕ → ℕ) (G : ∀ s, SimpleGraph (Fin (N s))),
      Tendsto N atTop atTop ∧ (∀ s, IsCritical (G s) k) ∧
      Tendsto (fun s => ((G s).edgeSet.ncard : ℝ) / (N s : ℝ) ^ 2) atTop
        (𝓝 (constructionDensity k)) := by
  sorry

/-- For every `k ≥ 8`, `limsup_{n → ∞} f_k(n) / n² ≥ c_k`. -/
theorem constructionDensity_le_limsup (k : ℕ) (hk : 8 ≤ k) :
    constructionDensity k ≤ limsup (fun n : ℕ => (f k n : ℝ) / (n : ℝ) ^ 2) atTop := by
  sorry

/-- **Corollary 2.** For every `k ≥ 8` with `k ≠ 9`, the density `c_k` is strictly larger than
Toft's coefficient `b_k` and than Erdős's coefficient `(1/2)(1 - 1/⌊k/3⌋)`, and `f_k(n)` is not
asymptotic to `(1/2)(1 - 1/⌊k/3⌋) n²`. -/
theorem coefficient_comparisons (k : ℕ) (hk : 8 ≤ k) (h9 : k ≠ 9) :
    toftCoefficient k < constructionDensity k ∧
    erdosCoefficient k < constructionDensity k ∧
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (f k n : ℝ))
      (fun n : ℕ => erdosCoefficient k * (n : ℝ) ^ 2) := by
  sorry

/-- The asymptotic formula of Erdős Problem 917 does not hold for all `k ≥ 6` divisible by
three. (Formal Conjectures states the positive assertion as `erdos_917.variants.three_dvd`.) -/
theorem not_asymptotic_three_dvd :
    ¬ ∀ k : ℕ, 6 ≤ k → 3 ∣ k →
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (f k n : ℝ))
        (fun n : ℕ => 1/2*(1-1/((k/3 : ℕ) : ℝ)) * (n : ℝ) ^ 2) := by
  sorry

/-- The same conclusions with edge-deletion criticality: for every `k ≥ 8`,
`limsup_{n → ∞} fk k n / n² ≥ c_k`, and for `k ≠ 9`, `fk k n` is not asymptotic to
`(1/2)(1 - 1/⌊k/3⌋) n²`. -/
theorem edgeCritical_extremal (k : ℕ) (hk : 8 ≤ k) :
    constructionDensity k ≤ limsup (fun n : ℕ => (fk k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
    (k ≠ 9 → ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (fk k n : ℝ))
      (fun n : ℕ => erdosCoefficient k * (n : ℝ) ^ 2)) := by
  sorry

end Erdos917
