module

public import ConductorDescent.SmallNorm.CycleLengths

/-!
# Prime partitions above least prime five

For a positive total length through nineteen, the even case has two cycles.
A nonsingle odd partition has a pentagon and two further cycles of
length at most seven.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

variable {k q : ℕ} {X : Multiset ℂ}

/-- The five even lengths from ten to eighteen. -/
@[expose]
def FiveEven (k : ℕ) (X : Multiset ℂ) : Prop :=
  (X.card = 10 ∧ Two k 5 5 X) ∨
  (X.card = 12 ∧ Two k 5 7 X) ∨
  (X.card = 14 ∧ Two k 7 7 X) ∨
  (X.card = 16 ∧ Two k 5 11 X) ∨
  (X.card = 18 ∧ (Two k 5 13 X ∨ Two k 7 11 X))

/-- The three odd lengths at which three cycles fit. -/
@[expose]
def FiveOdd (k : ℕ) (X : Multiset ℂ) : Prop :=
  (X.card = 15 ∧ Three k 5 5 5 X) ∨
  (X.card = 17 ∧ Three k 5 5 7 X) ∨
  (X.card = 19 ∧ Three k 5 7 7 X)

theorem prime_to_sixteen (qp : q.Prime) (lo : 5 ≤ q) (hi : q ≤ 16) :
    q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have test : ∀ i : Fin 17, 5 ≤ i.val → i.val.Prime →
      i.val = 5 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 13 := by decide
  exact test ⟨q, by omega⟩ lo qp

theorem five_even (ho : Odd k) (least : 5 = k.minFac) (cyc : Cycles k X)
    (pos : 0 < X.card) (even : Even X.card) (size : X.card ≤ 19) : FiveEven k X := by
  obtain ⟨r, s, rp, sp, lo, le, sum, form⟩ := sorted_two ho least cyc pos even (by omega)
  have := prime_to_sixteen rp lo (by omega)
  have := prime_to_sixteen sp (by omega) (by omega)
  rcases (show (r = 5 ∧ s = 5) ∨ (r = 5 ∧ s = 7) ∨ (r = 7 ∧ s = 7) ∨
      (r = 5 ∧ s = 11) ∨ (r = 5 ∧ s = 13) ∨ (r = 7 ∧ s = 11) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨by omega, form⟩
  · exact .inr (.inl ⟨by omega, form⟩)
  · exact .inr (.inr (.inl ⟨by omega, form⟩))
  · exact .inr (.inr (.inr (.inl ⟨by omega, form⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by omega, .inl form⟩)))
  exact .inr (.inr (.inr (.inr ⟨by omega, .inr form⟩)))

theorem five_odd (ho : Odd k) (least : 5 = k.minFac) (cyc : Cycles k X)
    (odd : Odd X.card) (size : X.card ≤ 19) :
    (X.card.Prime ∧ X.card ∣ k ∧ ∃ a ∈ roots k, X = cycleBag X.card a) ∨ FiveOdd k X := by
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 5) : X.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    by_contra! h
    have := prime_to_sixteen rp (by omega) (by omega)
    omega
  rcases odd_partition ho least (by decide) cyc odd (by omega) next with
    one | ⟨r, s, rp, sp, lo, le, sum, form⟩
  · exact .inl one
  have := prime_to_sixteen rp lo (by omega)
  have := prime_to_sixteen sp (by omega) (by omega)
  right
  rcases (show (r = 5 ∧ s = 5) ∨ (r = 5 ∧ s = 7) ∨ (r = 7 ∧ s = 7) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl ⟨by omega, form⟩
  · exact .inr (.inl ⟨by omega, form⟩)
  exact .inr (.inr ⟨by omega, form⟩)

end ConductorDescent.SmallNorm
