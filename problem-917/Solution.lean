module

public import Erdos917

@[expose] public section

/-!
# Proofs of the statements in `Challenge.lean`

Apart from `f`, the definitions used in `Challenge.lean` (`IsCritical`, `IsEdgeCritical`,
`edgeCount`, `fk`, `constructionDensity`, `erdosCoefficient`, `toftDelta`, `toftCoefficient`) are
the ones in `Erdos917/Definitions.lean` and `Erdos917/General/Comparisons.lean`. The
construction is `Erdos917.dense_critical_graphs` in `Erdos917/General/Main.lean`, and the
edge-deletion statements are `Erdos917.fk_limsup_ge_density` and `Erdos917.corollary_two` in
`Erdos917/General/Comparisons.lean`. The extremal function `f` is bounded by `fk`, since every
`k`-critical graph is edge-critical.
-/

namespace Erdos917

open Filter Topology

noncomputable def f (k n : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin n), IsCritical G k ∧ G.edgeSet.ncard = m}

private lemma edgeCount_eq_ncard {V : Type*} (G : SimpleGraph V) :
    edgeCount G = G.edgeSet.ncard :=
  Nat.card_coe_set_eq _

private lemma f_le_fk (k n : ℕ) : f k n ≤ fk k n := by
  apply csSup_le'
  rintro m ⟨G, hG, rfl⟩
  rw [← edgeCount_eq_ncard]
  exact edgeCount_le_fk hG

private lemma ncard_le_f {k n : ℕ} {G : SimpleGraph (Fin n)} (hG : IsCritical G k) :
    G.edgeSet.ncard ≤ f k n := by
  refine le_csSup ⟨n ^ 2, ?_⟩ ⟨G, hG, rfl⟩
  rintro m ⟨H, hH, rfl⟩
  rw [← edgeCount_eq_ncard]
  exact (edgeCount_le_fk hH).trans (fk_le_square k n)

theorem exists_critical_graphs_density (k : ℕ) (hk : 8 ≤ k) :
    ∃ (N : ℕ → ℕ) (G : ∀ s, SimpleGraph (Fin (N s))),
      Tendsto N atTop atTop ∧ (∀ s, IsCritical (G s) k) ∧
      Tendsto (fun s => ((G s).edgeSet.ncard : ℝ) / (N s : ℝ) ^ 2) atTop
        (𝓝 (constructionDensity k)) := by
  obtain ⟨N, G, hN, hG, hd⟩ := dense_critical_graphs k hk
  refine ⟨N, G, hN, hG, ?_⟩
  simp_rw [← edgeCount_eq_ncard]
  exact hd

theorem constructionDensity_le_limsup (k : ℕ) (hk : 8 ≤ k) :
    constructionDensity k ≤ limsup (fun n : ℕ => (f k n : ℝ) / (n : ℝ) ^ 2) atTop := by
  obtain ⟨N, G, hN, hG, hd⟩ := exists_critical_graphs_density k hk
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => (f k n : ℝ) / (n : ℝ) ^ 2) := by
    refine isBoundedUnder_of_eventually_le (a := 1) (Eventually.of_forall fun n => ?_)
    refine le_trans ?_ (fk_density_le_one k n)
    exact div_le_div_of_nonneg_right (by exact_mod_cast f_le_fk k n) (sq_nonneg _)
  apply le_limsup_of_le hb
  intro b hbound
  apply le_of_tendsto hd
  filter_upwards [hN.eventually hbound] with s hs
  exact (div_le_div_of_nonneg_right
    (show ((G s).edgeSet.ncard : ℝ) ≤ f k (N s) from by exact_mod_cast ncard_le_f (hG s))
    (sq_nonneg _)).trans hs

theorem coefficient_comparisons (k : ℕ) (hk : 8 ≤ k) (h9 : k ≠ 9) :
    toftCoefficient k < constructionDensity k ∧
    erdosCoefficient k < constructionDensity k ∧
    ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (f k n : ℝ))
      (fun n : ℕ => erdosCoefficient k * (n : ℝ) ^ 2) := by
  have he := (erdosCoefficient_lt_density k hk h9).trans_le (constructionDensity_le_limsup k hk)
  refine ⟨toftCoefficient_lt_density k hk h9, erdosCoefficient_lt_density k hk h9, ?_⟩
  intro h
  exact (ne_of_gt he) (quadratic_asymptotic_density h).limsup_eq

theorem not_asymptotic_three_dvd :
    ¬ ∀ k : ℕ, 6 ≤ k → 3 ∣ k →
      Asymptotics.IsEquivalent atTop (fun n : ℕ => (f k n : ℝ))
        (fun n : ℕ => 1/2*(1-1/((k/3 : ℕ) : ℝ)) * (n : ℝ) ^ 2) := by
  intro h
  exact (coefficient_comparisons 12 (by norm_num) (by norm_num)).2.2
    (h 12 (by norm_num) (by norm_num))

theorem edgeCritical_extremal (k : ℕ) (hk : 8 ≤ k) :
    constructionDensity k ≤ limsup (fun n : ℕ => (fk k n : ℝ) / (n : ℝ) ^ 2) atTop ∧
    (k ≠ 9 → ¬ Asymptotics.IsEquivalent atTop (fun n : ℕ => (fk k n : ℝ))
      (fun n : ℕ => erdosCoefficient k * (n : ℝ) ^ 2)) :=
  ⟨fk_limsup_ge_density k hk, fun h9 => (corollary_two k hk h9).2.2.2⟩

end Erdos917
