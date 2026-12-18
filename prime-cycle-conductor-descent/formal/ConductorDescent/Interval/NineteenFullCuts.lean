module

public import ConductorDescent.Interval.NineteenLengths
import ConductorDescent.Interval.TranslateCuts
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.SmallNorm.PrimeChanges
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# A solitary edge must touch the incomplete pentagon

An odd total forces an asymmetric count at a pair of opposite
lags. Congruence modulo five then means full alignment. The
self-overlap would be invariant under a generating shift modulo
five, although it cannot vanish everywhere modulo five.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [Group G] {P Q : Finset G}

private theorem all_multiples {G : Type u} [Fintype G] [CommGroup G]
    (n : Fintype.card G = 19) {P Q : Finset G} {s : G}
    (size : P.card = 5) (ne : s ≠ 1) (shift : P.image (· * s) = Q)
    (rev : ∀ t, cuts P Q t⁻¹ % 5 = cuts P Q t % 5) : False := by
  have step (t : G) : cuts P P (t * s ^ 2) % 5 = cuts P P t % 5 := by
    have eq := rev (s * t)
    rw [cuts_inv, cuts_translate shift, ← cuts_inv P Q (s * t), cuts_translate shift,
      show s * (s * t) = t * s ^ 2 by rw [sq]; ac_rfl,
      show s * (s * t)⁻¹ = t⁻¹ by rw [mul_inv_rev,mul_comm s,mul_assoc,inv_mul_cancel,mul_one],
      cuts_inv] at eq
    exact eq
  let U := univ.filter fun x => cuts P P x % 5 = 0
  have pos : 0 < U.card :=
    card_pos.mpr ⟨1, mem_filter.mpr ⟨mem_univ _,by simp [cuts,size]⟩⟩
  have dvd := stable_card U (t := s ^ 2) fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(step x).trans (mem_filter.mp hx).2⟩
  have prime : (Fintype.card G).Prime := by rw [n]; decide
  have ns : s ^ 2 ≠ 1 := fun bad => by
    have dv := orderOf_dvd_of_pow_eq_one bad
    rw [full_order prime ne,n] at dv
    exact (by decide : ¬ 19 ∣ 2) dv
  rw [full_order prime ns] at dvd
  have eq : U = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _) (Nat.le_of_dvd pos dvd))
  have non := card_pos.mp (show 0 < P.card by omega)
  exact single_cuts (by decide : 2 ≤ 5) (by rw [n]; decide) size.le size.le non non
    (fun t => Nat.dvd_of_mod_eq_zero ((mem_filter.mp (show t ∈ U by rw [eq]; simp)).2))

theorem full_cuts (n : Fintype.card G = 19) (dis : Disjoint P Q)
    (a : P.card = 5) (b : Q.card = 5)
    (rev : ∀ t, cuts P Q t⁻¹ % 5 = cuts P Q t % 5) : False := by
  have zero : cuts P Q 1 = 0 := by
    rw [cuts,card_eq_zero]
    ext x
    simp only [mem_filter,mul_one,notMem_empty,iff_false]
    exact fun h => disjoint_left.mp dis h.1 h.2
  obtain ⟨s,full⟩ : ∃ s, cuts P Q s = 5 := by
    by_contra! none
    have low (t) : cuts P Q t < 5 :=
      lt_of_le_of_ne ((card_filter_le _ _).trans a.le) (none t)
    have same (t) := rev t
    have even := even_inverse (by rw [n]; decide) (cuts P Q) zero
      (fun t => by simpa only [Nat.mod_eq_of_lt (low _)] using same t)
    rw [cuts_sum,a,b] at even
    exact (by decide : ¬ 2 ∣ 5 * 5) even
  have ne : s ≠ 1 := by intro eq; rw [eq,zero] at full; contradiction
  have all : P.filter (fun x => x * s ∈ Q) = P :=
    eq_of_subset_of_card_le (filter_subset _ _) (a.trans full.symm).le
  have shift : P.image (· * s) = Q := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (show x ∈ P.filter (fun x => x * s ∈ Q) by rw [all]; exact hx)).2
    rw [card_image_of_injective _ (fun _ _ eq => mul_right_cancel eq), a,b]
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let : IsCyclic G := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans n)
  let : CommGroup G := IsCyclic.commGroup
  exact all_multiples n a ne shift rev

end ConductorDescent.Interval.Nineteen
