module

import ConductorDescent.Interval.Small.Nine.Inventory
public import ConductorDescent.Interval.Small.Nine.Alphabet
import ConductorDescent.Interval.TriangleRows

/-!
# The two possible forms of a positive row on eight sites
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem positive (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (pos : rowSum A = 1) :
    (∃ a, a ∈ roots k ∧ rowBag A = 1 ::ₘ cycleBag 7 a) ∨
    root 3 ::ₘ root 3 ^ 2 ::ₘ rowBag A = cycleBag 5 (root 3) + cycleBag 5 (root 3 ^ 2) := by
  let w := root 3
  have hw : IsPrimitiveRoot w 3 := root_primitive _ (by decide)
  let T := w ::ₘ w ^ 2 ::ₘ rowBag A
  have letters : AllLetters k T := by
    have ok : IsLetter k w := letter_of_dvd (least.symm ▸ Nat.minFac_dvd k) hw.pow_eq_one
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact ok
    rcases Multiset.mem_cons.mp hx with rfl | hx
    · exact letter_pow ok
    exact letters_rowBag _ legal _ hx
  have n : T.card = 10 := by simp [T, size]
  have zero : T.sum = 0 := by
    have h := hw.geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at h
    norm_num at h
    unfold T
    rw [Multiset.sum_cons, Multiset.sum_cons, show (rowBag A).sum = 1 from pos]
    linear_combination h
  have x : w ∈ T := Multiset.mem_cons_self _ _
  have y : w ^ 2 ∈ T := Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
  have split := short_zero_cycles ho least _ letters (by omega) zero
  obtain ⟨p,q,pp,_,lo,le,len,_,_,a,ha,b,hb,eq⟩ :=
    sorted_two ho least split (by omega) ⟨5,by omega⟩ (by omega)
  rw [eq] at x y
  have p4 : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pp)
  rcases (show p = 3 ∨ p = 5 by omega) with rfl | rfl
  · obtain rfl : q = 7 := by omega
    have at_base : a ^ 3 = 1 := by
      rcases Multiset.mem_add.mp x with l | l
      · exact (cycle_power (by decide) l).symm.trans hw.pow_eq_one
      have r := (Multiset.mem_add.mp y).resolve_right
        (NineSites.separate hw (by decide) (by decide) l)
      rw [← cycle_power pp r, pow_right_comm, hw.pow_eq_one, one_pow]
    rw [Eight.cycle_by_power pp (letter_ne_zero ho.pos.ne' ha) one_ne_zero
      (at_base.trans (one_pow _).symm), Triangles.triangle, one_mul, one_mul,
      Multiset.cons_add, Multiset.cons_add, Multiset.cons_add, zero_add,
      Multiset.cons_swap 1, Multiset.cons_swap 1] at eq
    exact .inl ⟨b,hb,by simpa only [T,w,Multiset.cons_inj_right] using eq⟩
  obtain rfl : q = 5 := by omega
  have align {u c : ℂ} (nu : u ≠ 0) (hc : c ∈ roots k) (mem : u ∈ cycleBag 5 c) :
      cycleBag 5 c = cycleBag 5 u :=
    Eight.cycle_by_power pp (letter_ne_zero ho.pos.ne' hc) nu (cycle_power pp mem).symm
  have nz := hw.ne_zero (by decide)
  right
  rcases Multiset.mem_add.mp x with l | l
  · have r := (Multiset.mem_add.mp y).resolve_left (NineSites.separate hw pp (by decide) l)
    rw [align nz ha l, align (pow_ne_zero _ nz) hb r] at eq
    exact eq
  have r := (Multiset.mem_add.mp y).resolve_right (NineSites.separate hw pp (by decide) l)
  rw [align nz hb l, align (pow_ne_zero _ nz) ha r, add_comm] at eq
  exact eq

end ConductorDescent.Interval.Small.EightSites
