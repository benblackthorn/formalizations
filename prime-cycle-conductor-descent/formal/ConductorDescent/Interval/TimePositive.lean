module

public import ConductorDescent.Interval.TimeOverlap
import ConductorDescent.Interval.TimeCuts
import ConductorDescent.Interval.TimeBlocks
import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Interval.SignedRows

/-!
# At order twenty-seven a positive row forces thirteen at each nonidentity lag

For least prime seven, a nineteen-block would force a nineteen-cycle at each such lag,
leaving at most four cycles to accommodate the crossings.
In the remaining partition, the two thirteens give the
three-label obstruction.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {t : G} {L : List ℕ} {a b : ℂ}

theorem Packing.large (h : Packing k (rowBag (correctedList A B t)) L)
    (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27) (size : L.sum = 56)
    (row : IsRow k A) (qp : q.Prime) (lo : 17 ≤ q) (sub : cycleBag q a ≤ rowBag A) :
    q ∈ L := by
  have low := overlap_bound ko.pos.ne' row q (a ^ q) t
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  rw [eq, powerCount_add, powerCount_cycle qp] at low
  have hi := h.eight ko least size
  obtain ⟨r, hr, dv⟩ := h.force (m := q) (b := 1) ko.pos.ne' (by rw [corrected_count]; omega)
  rwa [← (Nat.prime_dvd_prime_iff_eq (h.part hr).1 qp).mp dv]

private theorem no_nineteen (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (sub : cycleBag 7 a + cycleBag 19 b ≤ rowBag A) : False := by
  obtain ⟨S, T, dis, l, r, left, right⟩ := full_blocks ko.pos.ne'
    (by decide : Nat.Prime 7) (by decide : Nat.Prime 19) ha hb sub
  have cap : S.card * T.card ≤ (Fintype.card G - 1) * 4 := by
    apply capacity dis
    intro t ne
    obtain ⟨L, h, len⟩ := lag least n ko pair ne
    have mem := h.large ko least n len pair.1 (by decide : Nat.Prime 19) (by decide)
      (le_add_self.trans sub)
    exact (h.cross ko.pos.ne' pair.1 (by decide) (by decide) (by decide) left right).trans
      (h.four ko least len mem)
  rw [l, r, n] at cap
  contradiction

/-- A singleton together with two full thirteens. -/
@[expose]
def Thirteens (k : ℕ) (A : G → ℂ) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k, rowBag A = {1} + (cycleBag 13 a + cycleBag 13 b)

theorem positive (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27)
    (pair : (A, B) ∈ legendrePairs k G) (sum : rowSum A = 1) : Thirteens k A := by
  obtain ⟨Y, eq, letters, zero⟩ := positive_remainder ko.pos least (by decide)
    (fun q next => by have := next.lt; omega) pair.1 sum
  have len := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at len
  have cyc := short_zero_cycles ko least Y letters (by omega) zero
  obtain ⟨q, r, qp, rp, qd, rd, total, a, ha, b, hb, part⟩ :=
    two_of_even ko least cyc (by omega) ⟨13, by omega⟩ (by omega)
  rw [part] at eq
  have sizes : (q = 13 ∧ r = 13) ∨ (q = 7 ∧ r = 19) ∨ (q = 19 ∧ r = 7) := by
    have check : ∀ p : Fin 20, 7 ≤ p.val → p.val.Prime →
        p.val = 7 ∨ p.val = 11 ∨ p.val = 13 ∨ p.val = 17 ∨ p.val = 19 := by decide
    have l := Nat.minFac_le_of_dvd qp.two_le qd
    have s := Nat.minFac_le_of_dvd rp.two_le rd
    have u := check ⟨q, by omega⟩ (by dsimp; omega) qp
    have v := check ⟨r, by omega⟩ (by dsimp; omega) rp
    dsimp only at u v
    omega
  rcases sizes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨a, ha, b, hb, eq⟩
  · exact (no_nineteen ko least n pair ha hb (by rw [eq]; exact le_add_self)).elim
  · exact (no_nineteen ko least n pair hb ha (by
      rw [eq, add_comm (cycleBag 7 b)]
      exact le_add_self)).elim

theorem Packing.thirteen (h : Packing k (rowBag (correctedList A B t)) L)
    (ko : Odd k) (least : 7 = k.minFac) (n : Fintype.card G = 27) (size : L.sum = 56)
    (row : IsRow k A) (plus : Thirteens k A) : 13 ∈ L := by
  obtain ⟨a, ha, b, hb, eq⟩ := plus
  obtain ⟨S, T, dis, l, r, left, right⟩ := full_blocks ko.pos.ne'
    (by decide : Nat.Prime 13) (by decide : Nat.Prime 13) ha hb
    (show cycleBag 13 a + cycleBag 13 b ≤ rowBag A by rw [eq]; exact le_add_self)
  obtain ⟨q, hq, dv⟩ := h.force_two ko least n size row dis left right
    (dvd_refl 13) (dvd_refl 13) (by omega) (by omega) (by omega)
  rwa [← (Nat.prime_dvd_prime_iff_eq (h.part hq).1 (by decide)).mp dv]

end ConductorDescent.Interval.Time
