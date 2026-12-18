module

public import ConductorDescent.Interval.NineteenDisplay
import ConductorDescent.Interval.NineteenDuplicates

/-!
# The two possible partitions of a corrected list

A packing consists of eight pentagons or one pentagon and
five heptagons. This holds at each nonidentity shift and for
every choice of the splitting.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {V : Quartet k A} {W : Quartet k B} {X Y : Multiset ℂ}
  {L : List ℕ} {t : G} {z w : ℂ} {D S T U : Finset ℂ}
  {H : Display k A B}

private theorem full (h : ∀ p ∈ L, p = 5 ∨ p = 7) :
    L.count 5 + L.count 7 = L.length ∧ L.sum = 5 * L.count 5 + 7 * L.count 7 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have := ih (fun q mem => h q (List.mem_cons_of_mem _ mem))
    rcases h p (by simp) with rfl | rfl <;>
      simp only [List.length_cons, List.sum_cons, List.count_cons, beq_iff_eq] <;>
      norm_num <;> omega

namespace Display

variable (H : Display k A B)
include H

theorem short_primes (pack : Packing k (rowBag (correctedList A B t)) L)
    (p : ℕ) (mem : p ∈ L) : p = 5 ∨ p = 7 := by
  have small : p < 11 :=
    Nat.lt_of_not_ge (fun high => Major.impossible (H := H) (q := p) ⟨high,t,L,pack,mem⟩)
  obtain ⟨pp,pd,_⟩ := pack.part mem
  have lo := H.pair.least.trans_le (Nat.minFac_le_of_dvd pp.two_le pd)
  have := prime_to_sixteen pp lo (by omega)
  omega

theorem short_forms (pack : Packing k (rowBag (correctedList A B t)) L) :
    ((∀ p ∈ L, p = 5) ∧ L.count 5 = 8 ∧ L.count 7 = 0) ∨
      (L.count 5 = 1 ∧ L.count 7 = 5) := by
  obtain ⟨len,cost⟩ := full (H.short_primes pack)
  have sum := (H.pair.forty pack).sum
  by_cases seven : L.count 7 = 0
  · exact .inl ⟨fun _ hp => all_five (by omega) hp, by omega, seven⟩
  exact .inr (by omega)

end Display

end ConductorDescent.Interval.Nineteen
