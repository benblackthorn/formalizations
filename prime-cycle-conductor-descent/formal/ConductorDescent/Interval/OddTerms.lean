module

public import ConductorDescent.Interval.OddExtremes
public import ConductorDescent.Interval.OppositeCuts

/-!
# Counting at the positive or negative odd label

When the two odd labels are opposite and the even labels vanish,
the first odd label selects crossings from its slot to the even sites
and from the even sites to the opposite slot.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

open Finset
open scoped Classical

namespace Slots

variable {p : ℕ} {G : Type u} [Group G] [Fintype G]
  {A B : Slots p (Fin 3) G} {a b : Fin 3 → ℤ} {i j : Fin 3}

private theorem cuts_on (P Q : Finset G) (t : G) :
    cuts P Q t = ∑ x, if x ∈ P ∧ x * t ∈ Q then 1 else 0 := by
  simp only [cuts, sum_boole, Nat.cast_id]
  apply congrArg Finset.card
  ext x
  simp

private theorem signed_indicator (u : ℤ) (hu : u ≠ 0) {x y : ℤ}
    (hx : x = u ∨ x = -u ∨ x = 0) (hy : y = u ∨ y = -u ∨ y = 0) :
    (if x - y = u then (1 : ℕ) else 0) =
      (if x = u ∧ y = 0 then 1 else 0) + (if x = 0 ∧ y = -u then 1 else 0) := by
  split_ifs <;> omega

theorem signed_terms (ne : i ≠ j) (pair : oddSites a = {i, j}) (opp : a j = -a i)
    (rest : ∀ k, k ≠ i → k ≠ j → a k = 0) (A : Slots p (Fin 3) G) (t : G) :
    A.terms a (a i) t =
      cuts (A.sites (some i)) (oddSites (A.lift a))ᶜ t +
        cuts (oddSites (A.lift a))ᶜ (A.sites (some j)) t := by
  have oi := (odd_pair pair).1
  have nz : a i ≠ 0 := by rw [Int.odd_iff] at oi; omega
  have desc (x : G) : (A.lift a x = a i ∨ A.lift a x = -a i ∨ A.lift a x = 0) ∧
      (x ∈ A.sites (some i) ↔ A.lift a x = a i) ∧
      (x ∈ A.sites (some j) ↔ A.lift a x = -a i) ∧
      (x ∈ (oddSites (A.lift a))ᶜ ↔ A.lift a x = 0) := by
    rw [← A.odd_union pair, mem_compl, mem_union, A.mem_sites, A.mem_sites, lift]
    cases h : A.slot x with
    | none => simp [nz, nz.symm]
    | some k =>
      by_cases h1 : k = i
      · subst k
        simp [ne, nz, show a i ≠ -a i by omega]
      by_cases h2 : k = j
      · subst k
        simp [h1, opp, nz, show -a i ≠ a i by omega]
      simp [h1, h2, nz.symm, nz, rest k h1 h2]
  rw [terms, card_filter, cuts_on, cuts_on, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  obtain ⟨hx, sx, _, zx⟩ := desc x
  obtain ⟨hy, _, sy, zy⟩ := desc (x * t)
  simp only [sx, sy, zx, zy]
  refine Eq.trans ?_ (signed_indicator _ nz hx hy)
  congr 1

theorem no_opposite (pp : p.Prime) (lo : 3 ≤ p)
    (n : Fintype.card G = 4 * p - 1) (empty : (oddSites b).card = 0)
    (ne : i ≠ j) (pair : oddSites a = {i, j}) (opp : a j = -a i)
    (div : Divisible A B a b) (dvd : ∀ t, p ∣ cross (oddSites (A.lift a)) t) : False := by
  have oi := (odd_pair pair).1
  have nz : a i ≠ 0 := by rw [Int.odd_iff] at oi; omega
  have rest := opposite_remaining empty ne pair opp (div.no_isolated pp.two_le (end_coprime n).1)
  apply opposite_cuts (pp.odd_of_ne_two (by omega)) pp.two_le n (A.full_card pp.pos i)
    (A.full_card pp.pos j) (A.disjoint_slots ne) (A.odd_union pair) dvd
  intro t
  have h := div _ nz t
  rw [terms_zero B b (fun x y => even_gap empty x y oi), Nat.add_zero,
    signed_terms ne pair opp rest] at h
  exact h

end Slots

end ConductorDescent.Interval
