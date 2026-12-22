import FaudreeSchelpAllN

/-!
### Frozen Independent Referee Audit for All `n >= 11`

Binds the main Ramsey equality and both definition-free raw edge-coloring bounds
strictly to immutable target types using zero `set_option` directives and verifies
that all axioms remain strictly within `[propext, Classical.choice, Quot.sound]`.
-/

namespace RefereeIndependentCheck

theorem frozen_faudree_schelp_all_n_from_11 :
    ∀ n : ℕ, 11 ≤ n →
      SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph n) 3 = 2 * (n - 1) + n % 2 :=
  FaudreeSchelpAllN.faudree_schelp_all_n_from_11

theorem frozen_raw_upper_from_11 :
    ∀ n : ℕ, 11 ≤ n →
      ∀ c : Fin (2 * (n - 1) + n % 2) → Fin (2 * (n - 1) + n % 2) → Fin 3,
        (∀ x y, c x y = c y x) →
        ∃ k : Fin 3, ∃ f : Fin n → Fin (2 * (n - 1) + n % 2), Function.Injective f ∧
          ∀ i : ℕ, ∀ hi : i + 1 < n, c (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) = k :=
  FaudreeSchelpAllN.referee_raw_faudree_schelp_upper_from_11

theorem frozen_raw_lower_from_11 :
    ∀ n : ℕ, 11 ≤ n →
      ∃ c : Fin (2 * (n - 1) + n % 2 - 1) → Fin (2 * (n - 1) + n % 2 - 1) → Fin 3,
        (∀ x y, c x y = c y x) ∧
        ¬ ∃ k : Fin 3, ∃ f : Fin n → Fin (2 * (n - 1) + n % 2 - 1), Function.Injective f ∧
          ∀ i : ℕ, ∀ hi : i + 1 < n, c (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) = k :=
  FaudreeSchelpAllN.referee_raw_faudree_schelp_lower_from_11

end RefereeIndependentCheck

#print axioms RefereeIndependentCheck.frozen_faudree_schelp_all_n_from_11
#print axioms RefereeIndependentCheck.frozen_raw_upper_from_11
#print axioms RefereeIndependentCheck.frozen_raw_lower_from_11
