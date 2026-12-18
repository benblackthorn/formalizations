module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.LastDomination
public import ConductorDescent.Interval.LastBatches

/-!
# Regular lags must repeat the identity label

Otherwise any batch label would be a nonidentity ratio
too frequent for the domination bound. With two batches
the product condition forces both labels to be one. With
three, either one or all three labels are one.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {d e z : ℂ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ} {t : G}
variable {Y : Multiset ℂ} {i q m : ℕ}

private theorem count (hz : IsLetter 7 z)
    (eq : (rowBag (correctedList A B t)).map (· ^ 143) = i • seven + q • Y) :
    powerCount 143 z (rowBag (correctedList A B t)) = i + q * Y.count z := by
  rw [powerCount, eq, Multiset.count_add, Multiset.count_nsmul, Multiset.count_nsmul,
    seven_count hz, mul_one]

private theorem positive (l : Half A d m) (r : Half B e m) (gap : 4 * m < q + 2)
    (pos : 0 < Y.card) (valid : AllLetters 7 Y)
    (eq : (rowBag (correctedList A B t)).map (· ^ 143) = i • seven + q • Y) :
    0 < Y.count 1 := by
  by_contra! low
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp pos
  have ne : a ≠ 1 := fun e => (Multiset.count_eq_zero.mp (by omega : Y.count 1 = 0)) (e ▸ ha)
  have base := count (show IsLetter 7 1 from one_pow _) eq
  have other := count (valid _ ha) eq
  rw [hits_one, show Y.count 1 = 0 by omega, mul_zero] at base
  rw [hits_other A B t ne] at other
  have := ratio l r t (letter_ne_zero (by decide) (valid _ ha)) ne
  have := Nat.mul_le_mul_left q (show 1 ≤ Y.count a from Multiset.count_pos.mpr ha)
  omega

theorem Regular.two (h : Regular 4 q 2 (rowBag (correctedList A B t)))
    (l : Half A d m) (r : Half B e m) (gap : 4 * m < q + 2) :
    hits A B t 1 = 2 + q * 2 ∧ ∀ z, IsLetter 7 z → z ≠ 1 → hits A B t z = 4 := by
  obtain ⟨U, size, tel, valid, eq⟩ := h
  have := positive l r gap (by omega : 0 < U.card) valid eq
  have ones := (pair_ones size tel).resolve_left (by omega)
  constructor
  · have main := count (show IsLetter 7 1 from one_pow _) eq
    rw [hits_one, ones] at main
    omega
  intro z hz ne
  have all := Multiset.count_eq_card.mp (ones.trans size.symm)
  have zero : U.count z = 0 := Multiset.count_eq_zero.mpr (fun hit => ne (all _ hit).symm)
  have other := count hz eq
  rwa [hits_other A B t ne, zero, mul_zero, add_zero] at other

theorem Regular.three (h : Regular 3 11 3 (rowBag (correctedList A B t)))
    (l : Half A d 3) (r : Half B e 3) :
    (hits A B t 1 = 12 ∨ hits A B t 1 = 34) ∧
      ∀ z, IsLetter 7 z → z ≠ 1 → ∃ j, hits A B t z = 3 + 11 * j := by
  obtain ⟨U, size, tel, valid, eq⟩ := h
  have := positive l r (by decide : 4 * 3 < 11 + 2) (by omega : 0 < U.card) valid eq
  have := triple_ones size tel
  constructor
  · have main := count (show IsLetter 7 1 from one_pow _) eq
    rw [hits_one] at main
    omega
  intro z hz ne
  exact ⟨U.count z, (hits_other A B t ne).symm.trans (count hz eq)⟩

end ConductorDescent.Interval.Last
