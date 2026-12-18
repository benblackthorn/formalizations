module

public import ConductorDescent.Interval.NineteenBoth
import ConductorDescent.Interval.StrictLag

/-!
# No pair has two mixed rows

Different long primes would force four cycles at every lag,
whereas the seven-block needs a lag with six. In the remaining
unequal configuration a full thirteen-block supplements the
labels from a negative row.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {P : Division k q s A} {Q : Division k p r B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ}

private theorem uneven_fixed (h : Pair k A B) (P : Division k 7 13 A) (Q : Division k 5 13 B)
    (t : G) : Fixed k (7 * 13) (rowBag (correctedList A B t)) := by
  intro p z pp dp hz sub
  by_contra ne
  have cases : p = 7 ∨ p = 13 := (pp.dvd_mul.mp dp).imp
    ((Nat.prime_dvd_prime_iff_eq pp P.form.left).mp)
    ((Nat.prime_dvd_prime_iff_eq pp P.form.right).mp)
  have left := (P.direction_cap h.least t (by decide : 7 ∣ 7 * 13) (by decide)
    pp dp hz ne).2 (P.sites.2.2.2.2 rfl rfl)
  have right := Q.five_hits t pp (by omega) (by decide : 13 ∣ 7 * 13) dp ne
  have many := needed h.hk pp hz (off_of_power dp ne) sub
  omega

private theorem uneven (h : Pair k A B) (P : Division k 7 13 A) (Q : Division k 5 13 B) :
    False := by
  have a := P.align h (uneven_fixed h P Q)
  obtain ⟨t,L,pack,six⟩ := P.busy h rfl
  have left := P.agreements a t
  have right := Q.many (by decide : 13 ∣ 7 * 13) t
  have := P.sites.2.2.2.2 rfl rfl
  have := Q.sites.2.1 rfl
  have forty := h.forty pack
  have := ((forty.six six).2.1 (P.long_mem h pack)).1
  have := forty.sum
  have cost := expense h.hk pack (by decide : ¬ 5 ∣ 7 * 13) 1
  rw [corrected_count] at cost
  omega

private theorem distinct_long (h : Pair k A B) (P : Division k 7 11 A)
    (Q : Division k q 13 B) : False := by
  obtain ⟨t,L,pack,six⟩ := P.busy h rfl
  have := (h.forty pack).both (P.long_mem h pack) (Q.long_mem h.swap (Strict.reverse pack))
  omega

theorem two_mixed (h : Pair k A B) (P : Division k q s A) (Q : Division k p r B) :
    False := by
  rcases P.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases Q.shape with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact equal_mixed h P Q
  · exact uneven h P Q
  · exact distinct_long h.swap Q P
  · exact uneven h.swap Q P
  · exact equal_mixed h P Q
  · exact distinct_long h.swap Q P
  · exact distinct_long h P Q
  · exact distinct_long h P Q
  exact equal_mixed h P Q

end ConductorDescent.Interval.Nineteen
