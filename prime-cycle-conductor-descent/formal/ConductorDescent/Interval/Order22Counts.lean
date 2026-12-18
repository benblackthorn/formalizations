module

public import ConductorDescent.Interval.Order22Band
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.StrictPossibilities

/-!
# Multiplicities on the fixed outside cycle

Sevens contribute in whole batches to a projected label.
Each other cycle contributes once to every label on the
fixed cycle. The total weight then leaves only two choices.
-/

public section

namespace ConductorDescent.Interval.Order22

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q : ℕ} {X : Multiset ℂ} {D T : Finset ℂ} {L : List ℕ}

theorem start (hk : k ≠ 0) (least : 7 = k.minFac) (pack : Packing k X L)
    (size : L.sum = 46) (cover : X.card ≤ mass 7 D X + 4) :
    ∃ q T, Near D q T := by
  by_cases other : ∃ q ∈ L, q ≠ 7
  · obtain ⟨q, mem, diff⟩ := other
    obtain ⟨qp, qd, a, ha, sub⟩ := pack.part mem
    exact ⟨q, _, near hk least qp qd diff ha sub cover⟩
  have total (M : List ℕ) (every : ¬ ∃ q ∈ M, q ≠ 7) : 7 ∣ M.sum := by
    induction M with
    | nil => simp
    | cons x M ih =>
      push Not at every
      rw [List.sum_cons, every x (by simp)]
      exact dvd_add (dvd_refl _) (ih (by
        rintro ⟨q, mem, ne⟩
        exact ne (every q (List.mem_cons_of_mem _ mem))))
  have := total L other
  omega

theorem counts (hk : k ≠ 0) (least : 7 = k.minFac) (pack : Packing k X L)
    (cover : X.card ≤ mass 7 D X + 4) (size : D.card ≤ 13) (fixed : Near D q T)
    (z : ℂ) : ∃ i j a : ℕ, L.sum = 7 * i + q * j ∧ a ≤ i ∧
      powerCount 7 z X = 7 * a + if z ∈ T then j else 0 := by
  induction pack with
  | nil => exact ⟨0, 0, 0, by simp [powerCount]⟩
  | @cons r b Y M rp rd hb _ ih =>
    have bound : Y.card ≤ mass 7 D Y + 4 := by
      rw [Multiset.card_add, mass_add] at cover
      have := mass_le 7 D (cycleBag r b)
      omega
    obtain ⟨i, j, a, sum, cap, eq⟩ := ih bound
    rw [List.sum_cons, powerCount_add, eq]
    by_cases same : r = 7
    · subst r
      rcases SmallNorm.count_collapsed rp (dvd_refl 7) b z with h | h
      · exact ⟨i + 1, j, a, by omega, by omega, by omega⟩
      exact ⟨i + 1, j, a + 1, by omega, by omega, by omega⟩
    obtain ⟨rfl, val⟩ := (near hk least rp rd same hb le_self_add cover).unique fixed size
    refine ⟨i, j + 1, a, by rw [Nat.mul_succ]; omega, cap, ?_⟩
    by_cases hit : z ∈ T
    · have c := SmallNorm.count_projected (Nat.pos_of_ne_zero hk) hb rp
        ((Nat.coprime_primes rp (by decide : Nat.Prime 7)).mpr same) (val.symm ▸ hit)
      rw [ite_eq_left hit, ite_eq_left hit]
      omega
    have c : powerCount 7 z (cycleBag r b) = 0 :=
      Multiset.count_eq_zero.mpr fun h => hit (val ▸ Multiset.mem_toFinset.mpr h)
    rw [ite_eq_right hit, ite_eq_right hit]
    omega

theorem options (fixed : Near D q T) (size : D.card ≤ 13) {i j : ℕ} (sum : 46 = 7*i + q*j) :
    (q = 11 ∧ i = 5 ∧ j = 1) ∨ (q = 13 ∧ i = 1 ∧ j = 3) := by
  have := fixed.close
  have := fixed.large
  have := card_le_card (inter_subset_left (s₁ := D) (s₂ := T))
  have := primes fixed.prime (by omega) (by omega)
  rcases show q = 11 ∨ q = 13 ∨ q = 17 by omega with rfl | rfl | rfl <;> omega

end ConductorDescent.Interval.Order22
