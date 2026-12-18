module

public import ConductorDescent.Interval.NineteenCrossings

/-!
# Forcing the larger prime at every nonidentity lag

Thirteen follows from the long-block overlap. Without an eleven-cycle
a six-cycle splitting could meet the required count only with six
crossings. These would use all six labels, although the two
corrections already require two cycles on one label.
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

theorem six_or_less (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L) :
    L.length ≤ 4 ∨ L.length = 6 :=
  (h.forty pack).sizes.imp_right fun rest =>
    rest.resolve_right (fun a => P.no_eight B pack a.1 a.2)

theorem lower (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L) :
    L.length ≤ powerCount s 1 (rowBag (correctedList A B t)) := by
  have := P.six_or_less h pack
  have := P.cross pack
  have := P.required (dvd_refl s) t
  have m := P.shape
  unfold Mixed at m
  rw [corrected_count]
  omega

private theorem force_eleven (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L)
    (short : q = 7) (long : s = 11) : 11 ∈ L := by
  subst q s
  by_contra miss
  have top := pack.power_le h.hk (m := 11) (fun r hr dv => miss
    (by rwa [← (Nat.prime_dvd_prime_iff_eq (pack.part hr).1 (by decide)).mp dv])) 1
  rw [corrected_count] at top
  have req := (P.required (dvd_refl 11) t).2 rfl
  have := P.cross pack
  have := P.six_or_less h pack
  have len : L.length = 6 := by omega
  have full := ((h.forty pack).six len).1
  have rule (r) (hr : r ∈ L) : r ∣ 455 ∧ ¬ r ∣ 1 := by
    rcases accounted full hr with rfl | rfl | rfl | rfl
    · decide
    · decide
    · exact (miss hr).elim
    decide
  have bound := projection_budget h.hk pack (one_dvd 455) rule
  rw [corrected_count] at bound
  have := P.projected B t (m := 455) (.inr (by decide))
  omega

theorem long_mem (h : Pair k A B) (pack : Packing k (rowBag (correctedList A B t)) L) :
    s ∈ L := by
  by_cases eq : s = 13
  · have top := P.six_or_less h pack
    have bound := P.many (dvd_refl s) t
    have := (P.sites.2.2.1 eq).1
    obtain ⟨r,hr,dv⟩ := pack.force h.hk (m := s) (b := 1) (by rw [corrected_count]; omega)
    rwa [← (Nat.prime_dvd_prime_iff_eq (pack.part hr).1 P.form.right).mp dv]
  have m := P.shape
  unfold Mixed at m
  have l : s = 11 := by omega
  exact l.symm ▸ P.force_eleven h pack (by omega) l

end Division

end ConductorDescent.Interval.Nineteen
