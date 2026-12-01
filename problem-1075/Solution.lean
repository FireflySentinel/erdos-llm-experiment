module

public import Erdos1075

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

The hypergraph counterexamples are `Erdos1075.erdos1075_counterexamples` in
`Erdos1075/Main.lean`; they are stated there with the structure `UniformHypergraph`, whose edge
family is the `Finset` used in `Challenge.lean`. The remaining two theorems derive the failure of
the Problem 1075 assertion from them.
-/

namespace Erdos1075

open Filter

theorem counterexamples_of_five_le (r : ℕ) (hr : 5 ≤ r) (γ : ℝ)
    (hγ : 1 / (r : ℝ) ^ r < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀, ∃ H : Finset (Finset (Fin N)),
      (∀ e ∈ H, e.card = r) ∧
      (1 + ε) * ((N : ℝ) / r) ^ r ≤ (H.card : ℝ) ∧
      ∀ S : Finset (Fin N), S.Nonempty →
        ((H.filter (fun e => e ⊆ S)).card : ℝ) < γ * (S.card : ℝ) ^ r := by
  obtain ⟨ε, hε, h⟩ := erdos1075_counterexamples r hr γ hγ
  refine ⟨ε, hε, fun N₀ => ?_⟩
  obtain ⟨N, hN, H, hlarge, hsmall⟩ := h N₀
  exact ⟨N, hN, H.edges, H.uniform, hlarge, fun S hS => hsmall S hS⟩

theorem not_erdos_1075_of_five_le (r : ℕ) (hr : 5 ≤ r) :
    ¬ ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
          (∀ e ∈ H, e.card = r) → (1 + ε) * ((n : ℝ) / r) ^ r ≤ (H.card : ℝ) →
            ∃ S : Finset (Fin n), S.card = m n ∧
              c * (S.card : ℝ) ^ r ≤ ((H.filter (fun e => e ⊆ S)).card : ℝ) := by
  rintro ⟨c, hc, h⟩
  have hc' : 1 / (r : ℝ) ^ r < c := by rwa [one_div, ← inv_pow]
  obtain ⟨ε, hε, hcounter⟩ := counterexamples_of_five_le r hr c hc'
  obtain ⟨m, hm, hev⟩ := h ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev.and (hm.eventually_ge_atTop 1))
  obtain ⟨N, hN, H, hunif, hlarge, hsmall⟩ := hcounter N₀
  obtain ⟨hgood, hm1⟩ := hN₀ N hN
  obtain ⟨S, hS, hden⟩ := hgood H hunif hlarge
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  exact (not_le_of_gt (hsmall S hne)) hden

theorem not_erdos_1075 :
    ¬ ∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
      ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
        ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
          (∀ e ∈ H, e.card = r) → (1 + ε) * ((n : ℝ) / r) ^ r ≤ (H.card : ℝ) →
            ∃ S : Finset (Fin n), S.card = m n ∧
              c * (S.card : ℝ) ^ r ≤ ((H.filter (fun e => e ⊆ S)).card : ℝ) := by
  intro h
  exact not_erdos_1075_of_five_le 5 le_rfl (h 5 (by norm_num))

end Erdos1075
