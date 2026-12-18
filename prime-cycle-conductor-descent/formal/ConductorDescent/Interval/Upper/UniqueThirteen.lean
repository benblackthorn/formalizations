module

public import ConductorDescent.Interval.Upper.CycleCapacity
import ConductorDescent.SmallNorm.LineRestrictions

/-!
# Thirteen-cycles in corrected lists at order thirty-four lie in the 143rd roots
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
  {w : Triple k A} {v : Triple k B}

open SmallNorm

namespace Triple

theorem at_34 (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    (w.indices 11).card = 3 - w.e ∧ (w.indices 13).card = w.e := by
  obtain ⟨a, b⟩ := indices_card two
  have := w.mark
  omega

theorem only_thirteen (two : w.TwoPrimes) (n : Fintype.card G = 34) :
    ∀ i j, w.sizes i = 13 → w.sizes j = 13 → i = j := by
  have few : (univ.filter fun i => w.sizes i = 13).card ≤ 1 := by
    have eq : (univ.filter fun i => w.sizes i = 13).card = (w.indices 13).card := by
      rw [indices, card_filter, card_filter, Fin.sum_univ_four, Fin.sum_univ_three]
      have ne : w.sizes 3 ≠ 13 := (by decide : (11 : ℕ) ≠ 13)
      rw [ite_eq_right ne, add_zero]
      rfl
    rw [eq, (at_34 two n).2]
    have := w.mark
    omega
  exact fun i j l r => card_le_one.mp few i (mem_filter.mpr ⟨mem_univ i, l⟩)
    j (mem_filter.mpr ⟨mem_univ j, r⟩)

end Triple

variable [Group G] {t : G}

theorem thirteen_base (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (hz : z ∈ roots k) (sub : cycleBag 13 z ≤ rowBag (correctedList A B t)) :
    z ^ 143 = 1 := by
  obtain ⟨u⟩ := w.index b.hk.ne_zero first
  obtain ⟨y⟩ := v.index b.hk.ne_zero last
  by_contra ne
  have good := ratio_of_least b.odd.pos (by have := b.least; omega) (letter_pow hz) ne
  rcases line_alternative b.odd.pos pair.1 pair.2.1 u y (by decide : Nat.Prime 13)
    (by decide) hz ne sub with mem | many
  · rw [lines_empty u.nz ne (Triple.only_thirteen first n),
      lines_empty y.nz ne (Triple.only_thirteen last n), empty_union] at mem
    exact notMem_empty _ mem
  have lim : allowance 143 w.sizes w.phases 13 (z ^ 143) +
      allowance 143 v.sizes v.phases 13 (z ^ 143) ≤ 8 :=
    Nat.add_le_add (allowance_le.trans (four_directions _ u.nz good))
      (allowance_le.trans (four_directions _ y.nz good))
  omega

theorem thirteen_inside (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (sub : X ≤ rowBag (correctedList A B t)) (cycles : Uniform k 13 X) :
    ∀ z ∈ X, z ^ 143 = 1 := by
  induction cycles with
  | nil => simp
  | cons p a pp _ ha eq _ ih =>
    subst p
    have h := thirteen_base b pair n first last ha (le_self_add.trans sub)
    intro z hz
    rcases Multiset.mem_add.mp hz with l | r
    · rw [show 143 = 13 * 11 from rfl, pow_mul, cycle_power pp l, ← pow_mul]
      exact h
    exact ih (le_add_self.trans sub) z r

end ConductorDescent.Interval.Upper
