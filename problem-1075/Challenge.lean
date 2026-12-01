module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Counterexamples to Erdős Problem 1075

Erdős conjectured (Problem 1075 at erdosproblems.com; Erdős, *Extremal problems on graphs and
hypergraphs*, 1974, p. 80) that for every fixed `r ≥ 3` there is a constant `c_r > r^{-r}` with
the following property: for every `ε > 0`, every sufficiently large `r`-uniform hypergraph on `n`
vertices with at least `(1 + ε)(n / r)^r` edges contains a subgraph on `m` vertices with at least
`c_r m^r` edges, where `m = m(n) → ∞`.

This file states that the conjecture fails for every `r ≥ 5`.

Conventions. An `r`-uniform hypergraph on the vertex set `Fin n` is a finite family
`H : Finset (Finset (Fin n))` of `r`-element subsets of `Fin n`; edges have no multiplicity. The
subgraph induced by a vertex set `S` has edge set `H.filter (fun e => e ⊆ S)`, the edges of `H`
contained in `S`. No definitions beyond Mathlib are used.

* `Erdos1075.counterexamples_of_five_le`: for every `r ≥ 5` and every `γ > r^{-r}` there are
  `ε > 0` and arbitrarily large `r`-uniform hypergraphs with at least `(1 + ε)(N / r)^r` edges in
  which every nonempty vertex set `S` spans fewer than `γ |S|^r` edges.
* `Erdos1075.not_erdos_1075_of_five_le`: the assertion of Problem 1075 at a fixed uniformity
  `r` is false for every `r ≥ 5`.
* `Erdos1075.not_erdos_1075`: the assertion of Problem 1075 for all `r ≥ 3` is false. Its
  statement is the `erdos_1075` statement of the Formal Conjectures project, with that project's
  `H.IsUniform r` and `H.hypergraphInduce S` written out as above.

The cases `r = 3` and `r = 4` are not addressed.
-/

namespace Erdos1075

open Filter

/-- **Counterexamples for every `r ≥ 5`.** Let `r ≥ 5` and `γ > 1 / r^r`. Then there is `ε > 0`
such that for every `N₀` there are `N ≥ N₀` and an `r`-uniform hypergraph `H` on `Fin N` with
`e(H) ≥ (1 + ε)(N / r)^r`, such that every nonempty `S ⊆ Fin N` spans fewer than `γ |S|^r`
edges of `H`. -/
theorem counterexamples_of_five_le (r : ℕ) (hr : 5 ≤ r) (γ : ℝ)
    (hγ : 1 / (r : ℝ) ^ r < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ H : Finset (Finset (Fin N)),
      (∀ e ∈ H, e.card = r) ∧
      (1 + ε) * ((N : ℝ) / r) ^ r ≤ (H.card : ℝ) ∧
      ∀ S : Finset (Fin N), S.Nonempty →
        ((H.filter (fun e => e ⊆ S)).card : ℝ) < γ * (S.card : ℝ) ^ r := by
  sorry

/-- **Problem 1075 fails at every uniformity `r ≥ 5`.** For `r ≥ 5` there is no `c > r^{-r}`
such that for every `ε > 0` some `m : ℕ → ℕ` with `m n → ∞` has the property that, for all
sufficiently large `n`, every `r`-uniform hypergraph `H` on `Fin n` with
`e(H) ≥ (1 + ε)(n / r)^r` contains a vertex set `S` of size `m n` spanning at least `c |S|^r`
edges. -/
theorem not_erdos_1075_of_five_le (r : ℕ) (hr : 5 ≤ r) :
    ¬ ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
          (∀ e ∈ H, e.card = r) → (1 + ε) * ((n : ℝ) / r) ^ r ≤ (H.card : ℝ) →
            ∃ S : Finset (Fin n), S.card = m n ∧
              c * (S.card : ℝ) ^ r ≤ ((H.filter (fun e => e ⊆ S)).card : ℝ) := by
  sorry

/-- **Problem 1075 has a negative answer.** The assertion of Erdős Problem 1075, quantified over
all `r ≥ 3`, is false. -/
theorem not_erdos_1075 :
    ¬ ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
          (∀ e ∈ H, e.card = r) → (1 + ε) * ((n : ℝ) / r) ^ r ≤ (H.card : ℝ) →
            ∃ S : Finset (Fin n), S.card = m n ∧
              c * (S.card : ℝ) ^ r ≤ ((H.filter (fun e => e ⊆ S)).card : ℝ) := by
  sorry

end Erdos1075
