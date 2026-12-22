import RangeI_11_18
import RangeIIIMain
import RangeIVMain
import RangeVMain
import AllNTailMain

/-!
### Unconditional All-`n` Faudree-Schelp Theorem (`n >= 11`)

Unifies all five formally verified stock Lean 4.33.1 ranges:
  - Range I (`11 <= n <= 18`): `RangeI_11_18.faudree_schelp_range_i`
  - Range III (`n in {19, 20, 21, 22, 23, 25, 27, 29}`): `RangeIIIMain.faudree_schelp_range_iii`
  - Range IV (`n in {24, 26, 28} U [30, 94] U {96, 98, 100, 102}`): `RangeIVMain.faudree_schelp_range_iv`
  - Range V (`n in {95, 97, 99, 101} U [103, 650]`): `RangeVMain.faudree_schelp_range_v`
  - Range VI (`n >= 651`): `AllNTailMain.faudree_schelp_all_n_from_651`

Together with the known small values `2 <= n <= 10`, this establishes
`R_3(P_n) = 2 * (n - 1) + n % 2` for every `n >= 2`.
-/

namespace FaudreeSchelpAllN

theorem faudree_schelp_all_n_from_11 (n : ℕ) (hn : 11 ≤ n) :
    SimpleGraph.multicolourRamsey (SimpleGraph.pathGraph n) 3 = 2 * (n - 1) + n % 2 := by
  by_cases h18 : n ≤ 18
  · exact RangeI_11_18.faudree_schelp_range_i n hn h18
  by_cases h651 : 651 ≤ n
  · exact AllNTailMain.faudree_schelp_all_n_from_651 n h651
  by_cases h103 : 103 ≤ n
  · exact RangeVMain.faudree_schelp_range_v n (Or.inr (Or.inr (Or.inr (Or.inr ⟨h103, by omega⟩))))
  by_cases h95 : n = 95 ∨ n = 97 ∨ n = 99 ∨ n = 101
  · rcases h95 with rfl | rfl | rfl | rfl
    · exact RangeVMain.faudree_schelp_range_v 95 (Or.inl rfl)
    · exact RangeVMain.faudree_schelp_range_v 97 (Or.inr (Or.inl rfl))
    · exact RangeVMain.faudree_schelp_range_v 99 (Or.inr (Or.inr (Or.inl rfl)))
    · exact RangeVMain.faudree_schelp_range_v 101 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  by_cases h30 : 30 ≤ n
  · by_cases h94 : n ≤ 94
    · exact RangeIVMain.faudree_schelp_range_iv n (Or.inr (Or.inr (Or.inr (Or.inl ⟨h30, h94⟩))))
    · have h_even : n = 96 ∨ n = 98 ∨ n = 100 ∨ n = 102 := by omega
      rcases h_even with rfl | rfl | rfl | rfl
      · exact RangeIVMain.faudree_schelp_range_iv 96 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact RangeIVMain.faudree_schelp_range_iv 98 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact RangeIVMain.faudree_schelp_range_iv 100 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact RangeIVMain.faudree_schelp_range_iv 102 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · by_cases hev : n = 24 ∨ n = 26 ∨ n = 28
    · rcases hev with rfl | rfl | rfl
      · exact RangeIVMain.faudree_schelp_range_iv 24 (Or.inl rfl)
      · exact RangeIVMain.faudree_schelp_range_iv 26 (Or.inr (Or.inl rfl))
      · exact RangeIVMain.faudree_schelp_range_iv 28 (Or.inr (Or.inr (Or.inl rfl)))
    · have hiii : n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 := by omega
      exact RangeIIIMain.faudree_schelp_range_iii n hiii

theorem referee_raw_faudree_schelp_upper_from_11 (n : ℕ) (hn : 11 ≤ n)
    (c : Fin (2 * (n - 1) + n % 2) → Fin (2 * (n - 1) + n % 2) → Fin 3) :
    (∀ x y, c x y = c y x) →
    ∃ k : Fin 3, ∃ f : Fin n → Fin (2 * (n - 1) + n % 2), Function.Injective f ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n, c (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) = k := by
  intro hsym
  have hmem := Nat.sInf_mem (AllN.ramsey_nonempty n)
  have hEq : sInf {m : ℕ | ∀ G : Fin 3 → SimpleGraph (Fin m),
      (⊤ : SimpleGraph (Fin m)).IsEdgeColouring G → ∃ k, SimpleGraph.IsContained (SimpleGraph.pathGraph n) (G k)} =
      2 * (n - 1) + n % 2 :=
    faudree_schelp_all_n_from_11 n hn
  rw [hEq] at hmem
  exact (AllN.raw_iff n c hsym).mp (hmem _ (AllN.partition c hsym))

theorem referee_raw_faudree_schelp_lower_from_11 (n : ℕ) (hn : 11 ≤ n) :
    ∃ c : Fin (2 * (n - 1) + n % 2 - 1) → Fin (2 * (n - 1) + n % 2 - 1) → Fin 3,
      (∀ x y, c x y = c y x) ∧
      ¬ ∃ k : Fin 3, ∃ f : Fin n → Fin (2 * (n - 1) + n % 2 - 1), Function.Injective f ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n, c (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩) = k :=
  TheoremMMain.referee_raw_r3_pn_lower_all_n n (by omega)

end FaudreeSchelpAllN
