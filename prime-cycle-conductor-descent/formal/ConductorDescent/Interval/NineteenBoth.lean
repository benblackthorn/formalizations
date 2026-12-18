module

public import ConductorDescent.Interval.NineteenAligned
import ConductorDescent.Interval.StrictTotals

/-!
# Mixed pairs with equal block lengths

A seven-block forces some lag to use six cycles. The resulting
pentagons require more nonidentity labels than either row can
supply. When both short blocks are pentagons, the obstruction
instead comes from a prime outside five and thirteen.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

namespace Division

variable (P : Division k q s A)
include P

theorem busy (h : Pair k A B) (eq : q = 7) :
    ∃ t : G, ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length = 6 := by
  by_contra! miss
  have low (t : G) (ne : t ≠ 1) : cuts P.T P.S t ≤ 4 := by
    obtain ⟨L,pack⟩ := h.lag ne
    exact (P.cross pack).trans ((P.six_or_less h pack).resolve_right (miss t L pack))
  have := capacity P.dis.symm low
  have := h.size
  have := P.min_size.2 eq
  omega

theorem equal_fixed (h : Pair k A B) (R : Division k q s B) (t : G) :
    Fixed k (q * s) (rowBag (correctedList A B t)) := by
  intro p z pp dp hz sub
  by_contra ne
  have left := (P.direction_cap h.least t (dvd_mul_right q s) (dvd_mul_left s q)
    pp dp hz ne).1
  have right := (R.direction_cap h.least t (dvd_mul_right q s) (dvd_mul_left s q)
    pp dp hz ne).1
  have many := needed h.hk pp hz (off_of_power dp ne) sub
  have small := P.form.lower h.least
  have := P.form.sorted
  rcases pp.dvd_mul.mp dp with l | u
  · have := (Nat.prime_dvd_prime_iff_eq pp P.form.left).mp l
    omega
  have := (Nat.prime_dvd_prime_iff_eq pp P.form.right).mp u
  omega

end Division

theorem fifth_thirteen (h : Pair k A B)
    (pack : Packing k (rowBag (correctedList A B t)) L) (long : 13 ∈ L)
    (many : 36 ≤ powerCount 65 1 (rowBag (correctedList A B t))) : False := by
  have size := (h.forty pack).sum
  have allowed (p) (hp : p ∈ L) : p = 5 ∨ p = 13 ∨ p = 13 := by
    obtain ⟨pp,pd,_⟩ := pack.part hp
    by_cases d : p ∣ 65
    · rcases pp.dvd_mul.mp (show p ∣ 5 * 13 from d) with l | u
      · exact .inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp l)
      exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp u))
    have cost := expense h.hk pack d 1
    have pos := List.count_pos_iff.mpr hp
    have := Nat.mul_le_mul_left (p - 1) pos
    have := h.least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)
    omega
  obtain ⟨i,j,a,sum,len,_,pos,_⟩ := totals allowed
  have := pos long
  omega

theorem equal_mixed (h : Pair k A B) (P : Division k q s A) (R : Division k q s B) : False := by
  have a := P.align h (P.equal_fixed h R)
  have b := R.align h.swap (R.equal_fixed h.swap P)
  have many (t : G) : 36 ≤ powerCount (q * s) 1 (rowBag (correctedList A B t)) := by
    rw [corrected_count]
    have := P.agreements a t
    have := R.agreements b t
    have := P.sites.1
    have := R.sites.1
    omega
  by_cases eq : q = 7
  · obtain ⟨t,L,pack,six⟩ := P.busy h eq
    have long := P.long_mem h pack
    have forty := h.forty pack
    have five : 3 ≤ L.count 5 := by
      rcases P.shape with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩
      · have := (forty.six six).2.1 long
        omega
      · have := (forty.six six).2.1 long
        omega
      exact ((forty.six six).2.2 long).1.ge
    have out : ¬ 5 ∣ q * s := by
      subst q
      rcases P.shape with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
    have := expense h.hk pack out 1
    have := forty.sum
    have := many t
    omega
  have m := P.shape
  unfold Mixed at m
  obtain rfl : q = 5 := by omega
  obtain rfl : s = 13 := by omega
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by rw [h.size]; decide)
  obtain ⟨t,ne⟩ := exists_ne (1 : G)
  obtain ⟨L,pack⟩ := h.lag ne
  exact fifth_thirteen h pack (P.long_mem h pack) (many t)

end ConductorDescent.Interval.Nineteen
