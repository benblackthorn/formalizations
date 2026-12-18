module

public import ConductorDescent.Interval.Upper.Locate
import Mathlib.Tactic.FinCases

/-!
# The two possible block lengths in the remaining rows
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

namespace Triple

/-- All block lengths divide eleven times thirteen. -/
@[expose]
def TwoPrimes (w : Triple k A) : Prop :=
  ∀ i, w.width i = 11 ∨ w.width i = 13

theorem two_primes [Group G] (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34 ∨ Fintype.card G = 36 ∨ Fintype.card G = 38)
    (w : Triple k A) : w.TwoPrimes := by
  have lt : Fintype.card G + 1 < 4 * 11 := by omega
  have data : (w.q = 11 ∨ w.q = 13) ∧ (w.r = 11 ∨ w.r = 13) ∧
      (w.s = 11 ∨ w.s = 13) := by
    by_cases same : w.q = w.r ∧ w.r = w.s
    · have := w.length
      have := w.mark
      omega
    have h := alternative b pair.1 lt (by decide) (at_most_six b pair lt) w same
    rcases h with ⟨bad, _⟩ | ⟨_, l, m, r, _⟩
    · omega
    exact ⟨l, m, r⟩
  intro i
  fin_cases i
  · exact data.1
  · exact data.2.1
  exact data.2.2

/-- Label modulo the subgroup of order 143. -/
@[expose]
noncomputable def tag (w : Triple k A) (i : Fin 3) := w.phase i ^ 143

theorem tag_ne (hk : k ≠ 0) (w : Triple k A) (i : Fin 3) : w.tag i ≠ 0 :=
  pow_ne_zero _ (letter_ne_zero hk (w.facts i).2.2.1)

theorem edge {i j : Fin 3} (w : Triple k A) (hk : k ≠ 0)
    (eq : i = j) : w.tag i / w.tag j = 1 := by
  rw [eq, div_self (w.tag_ne hk j)]

end Triple

namespace Located

variable (u : Located w)

theorem block (hk : k ≠ 0) (i : Fin 3) : Block A (w.width i) (u.sites i) :=
  block_part (w.facts i).1 (letter_ne_zero hk (w.facts i).2.2.1)
    ((u.values i).le.trans (w.facts i).2.2.2.1)

theorem lower (i : Fin 3) : w.width i ≤ (u.sites i).card + 1 := by
  have h := (w.facts i).2.2.2.2
  rw [← u.values, Multiset.card_map, card_val] at h
  exact h

theorem small : u.rest.card ≤ 1 := by
  have cnt := congrArg Multiset.card u.outside
  rw [Multiset.card_map, card_val, Triple.remainder] at cnt
  split at cnt <;> simp_all only [Multiset.card_zero, Multiset.card_singleton] <;> omega

theorem value (two : w.TwoPrimes) {i : Fin 3} {x : G} (hx : x ∈ u.sites i) :
    A x ^ 143 = w.tag i := by
  have part : A x ∈ w.part i := by rw [← u.values]; exact Multiset.mem_map.mpr ⟨x, hx, rfl⟩
  have eq := cycle_power (w.facts i).1 (Multiset.mem_of_le (w.facts i).2.2.2.1 part)
  have dv : w.width i ∣ 143 := by rcases two i with h | h <;> rw [h] <;> decide
  obtain ⟨n, hn⟩ := dv
  unfold Triple.tag
  rw [hn, pow_mul, pow_mul, eq]

end Located

end ConductorDescent.Interval.Upper
