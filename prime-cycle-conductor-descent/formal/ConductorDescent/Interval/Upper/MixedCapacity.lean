module

public import ConductorDescent.Interval.Upper.MixedDirections

/-!
# Capacity of the mixed directions for a chosen set of labels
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

variable [Group G] {t : G} {S F D Z : Finset ℂ}

namespace Located

variable (u : Located w)

private theorem inject (hk : k ≠ 0) (row : IsRow k A) {i j : Fin 3} {x y : G}
    (mem : (i, j) ∈ w.mixedDirections)
    (lx : x ∈ u.sites i) (rx : x * t ∈ u.sites j) (ly : y ∈ u.sites i) (ry : y * t ∈ u.sites j)
    (eq : (A x * star (A (x * t))) ^ 13 = (A y * star (A (y * t))) ^ 13) : x = y := by
  have diff : w.width i ≠ w.width j := by
    rcases mem_union.mp mem with h | h
    · obtain ⟨l, r⟩ := mem_product.mp h
      exact ((mem_filter.mp l).2.trans_ne (by decide : (11 : ℕ) ≠ 13)).trans_eq
        (mem_filter.mp r).2.symm
    obtain ⟨l, r⟩ := mem_product.mp h
    exact ((mem_filter.mp l).2.trans_ne (by decide : (13 : ℕ) ≠ 11)).trans_eq
      (mem_filter.mp r).2.symm
  rw [star_eq_inv hk (row _), star_eq_inv hk (row _),
    ← div_eq_mul_inv, ← div_eq_mul_inv] at eq
  have nz (x) := letter_ne_zero hk (row x)
  have a := u.block hk i
  have b := u.block hk j
  exact (power_ratio (nz _) (nz _) (nz _) (w.facts i).1 (w.facts j).1 diff (by decide)
    (a.2 x lx y ly) (b.2 _ rx _ ry) eq).elim (a.1 lx ly) (fun e => mul_right_cancel (b.1 rx ry e))

theorem exceptions_bound (t : G) : (u.exceptional t).card ≤ 2 * (1 - w.e) := by
  rcases w.mark with h | h
  · rw [h]
    exact u.two_exceptions t
  have card := congrArg Multiset.card u.outside
  rw [Multiset.card_map, card_val, Triple.remainder, h,
    ite_eq_right (by decide : (1 : ℕ) ≠ 0), Multiset.card_zero] at card
  simp [exceptional, card_eq_zero.mp card]

include u in
theorem capacity (hk : k ≠ 0) (row : IsRow k A) (two : w.TwoPrimes) (ret : w.Retains S)
    (f : 1 ∈ F) (s : ratios S ⊆ F) (d : 1 ∈ D) (h : ratios (w.axis 13) ⊆ D)
    (away : ∀ z ∈ Z, z ∉ D) (roots : ∀ z ∈ Z, z ^ 11 = 1) (t : G) :
    (univ.filter fun x => (A x * star (A (x * t))) ^ 13 ∈ Z ∧
      (A x * star (A (x * t))) ^ 11 ∉ F).card ≤
      w.mixedDirections.card * Z.card + 2 * (1 - w.e) := by
  let val (x : G) := A x * star (A (x * t))
  let Q := (univ.filter fun x => val x ^ 13 ∈ Z ∧ val x ^ 11 ∉ F)
  have sub : Q ⊆ (Q \ u.exceptional t) ∪ u.exceptional t := by
    intro x hx
    by_cases ex : x ∈ u.exceptional t
    · exact mem_union_right _ ex
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx, ex⟩)
  apply le_trans ((card_le_card sub).trans (card_union_le _ _))
  apply Nat.add_le_add _ (u.exceptions_bound t)
  rw [← card_product]
  have parts (x : G) (hx : x ∈ Q \ u.exceptional t) := u.ordinary (mem_sdiff.mp hx).2
  choose! i j hi hj using parts
  apply card_le_card_of_injOn (fun x => ((i x, j x), val x ^ 13))
  · intro x hx
    obtain ⟨_, hz, off⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    have height : val x ^ 143 = 1 := by rw [show 143 = 13 * 11 by rfl, pow_mul]; exact roots _ hz
    exact mem_product.mpr
      ⟨u.mixed hk row two ret f s d h (hi x hx) (hj x hx) height off (away _ hz), hz⟩
  intro x hx y hy eq
  obtain ⟨ij, e⟩ := Prod.mk.inj eq
  obtain ⟨l, r⟩ := Prod.mk.inj ij
  obtain ⟨_, hz, off⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  have height : val x ^ 143 = 1 := by rw [show 143 = 13 * 11 by rfl, pow_mul]; exact roots _ hz
  have dir := u.mixed hk row two ret f s d h (hi x hx) (hj x hx) height off (away _ hz)
  exact u.inject hk row dir (hi x hx) (hj x hx) (by rw [l]; exact hi y hy)
    (by rw [r]; exact hj y hy) e

end Located

end ConductorDescent.Interval.Upper
