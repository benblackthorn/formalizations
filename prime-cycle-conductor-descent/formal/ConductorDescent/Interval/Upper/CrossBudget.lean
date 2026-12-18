module

public import ConductorDescent.Interval.Upper.Multiplicity
public import ConductorDescent.Interval.Upper.Bounds

/-!
# Charges after reserving the companion's repetitions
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

variable [Group G] {a c : ℂ}

/-- At each nonidentity lag there is a splitting into at most `j` prime
cycles, with the list of their lengths. -/
@[expose]
def AtMost (k j : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t : G, t ≠ 1 →
    ∃ L, Time.Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ j

theorem at_most_six (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (lt : Fintype.card G + 1 < 4 * p) : AtMost k 6 A B := by
  intro t ne
  obtain ⟨L, pack⟩ := Time.lengths (b.lists pair t ne)
  have hi := pack.limit b.odd b.least (corrected_length A B t)
  have small : (Fintype.card G + 1) / p < 4 := (Nat.div_lt_iff_lt_mul b.prime.pos).mpr lt
  exact ⟨L, pack, by omega⟩

theorem crossing_budget (b : Bounds k p G) (row : IsRow k A) (lim : AtMost k j A B)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (ha : a ∈ roots k) (hc : c ∈ roots k)
    (sub : X + Y ≤ rowBag A) (l : X ≤ cycleBag q a) (rgt : Y ≤ cycleBag r c)
    (sx : 2 ≤ X.card) (sy : 2 ≤ Y.card) :
    (X.card - 1) * (Y.card - 1) + (∑ t ∈ univ.erase 1, repeats B t) <
      (j - 2) * (Fintype.card G - 1) := by
  obtain ⟨S, T, dis, rfl, rfl⟩ := realize_two A sub
  simp only [Multiset.card_map, card_val] at sx sy ⊢
  have left := block_part qp (letter_ne_zero b.hk.ne_zero ha) l
  have right := block_part rp (letter_ne_zero b.hk.ne_zero hc) rgt
  have low := charge_strict qp rp diff (fun x => letter_ne_zero b.hk.ne_zero (row x))
    left right sx sy
  exact lt_of_lt_of_le (Nat.add_lt_add_right low _)
    (charged_with_repeats b.odd qp rp diff row left right dis lim)

theorem common_letter (b : Bounds k p G) (row : IsRow k A) (lim : AtMost k j A B)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (ha : a ∈ roots k) (hc : c ∈ roots k)
    (sub : X + Y ≤ rowBag A) (l : X ≤ cycleBag q a) (rgt : Y ≤ cycleBag r c)
    (xy : X.card ≤ Y.card) (sy : 1 ≤ Y.card)
    (short : (j - 2) * (Fintype.card G - 1) + Y.card < X.card * Y.card) :
    ∃ x ∈ X, x ∈ Y := by
  obtain ⟨S, T, dis, rfl, rfl⟩ := realize_two A sub
  simp only [Multiset.card_map, card_val] at xy sy short
  have left := block_part qp (letter_ne_zero b.hk.ne_zero ha) l
  have right := block_part rp (letter_ne_zero b.hk.ne_zero hc) rgt
  have high := charged_with_repeats b.odd qp rp diff row left right dis lim
  by_contra! apart
  have pure := pure_if_apart qp rp diff (fun x => letter_ne_zero b.hk.ne_zero (row x))
    left right sy xy (fun x hx y hy eq => apart _ (Multiset.mem_map.mpr ⟨x, hx, eq⟩)
      (Multiset.mem_map.mpr ⟨y, hy, rfl⟩))
  have total := card_filter_add_card_filter_not
    (s := S ×ˢ T) (fun z => Charged (A z.1 / A z.2))
  rw [card_product] at total
  omega

end ConductorDescent.Interval.Upper
