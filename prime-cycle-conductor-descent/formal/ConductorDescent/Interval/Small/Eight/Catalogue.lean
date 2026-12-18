module

public import ConductorDescent.Interval.Small.Eight.Negative
import ConductorDescent.Interval.TriangleRows

/-!
# Reading all signed inventories on eight sites
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}

variable {ξ x y : ℂ} {i j n : ℕ}


theorem positive_list (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (sum : rowSum A = 1) :
    ∃ n, 700 < n ∧ n < 718 ∧ Fits ξ (rowBag A) n := by
  rcases positive ho least size legal sum with ⟨a,ha,eq⟩ | eq
  · have nz := letter_ne_zero ho.pos.ne' ha
    rw [eq]
    by_cases base : a ^ 105 = 1
    · obtain ⟨i,hi,rot⟩ := NineSites.inside h (by decide) (by decide : 7 * 15 = 105) nz base
      refine ⟨701+i,by omega,by omega,_,_,NineSites.unused,?_⟩
      rw [rot, word, ite_eq_right (by omega : ¬ 701+i < 630),
        ite_eq_right (by omega : ¬ 701+i < 665), ite_eq_right (by omega : ¬ 701+i < 700),
        ite_eq_right (by omega : 701+i ≠ 700), ite_eq_left (by omega : 701+i < 716),
        Nat.add_sub_cancel_left, seven_bag h (by omega),
        NineSites.read_base _ _ _ (by omega : i < 105)]
    refine ⟨716,by decide,by decide,_,_,NineSites.spare nz base,?_⟩
    change 1 ::ₘ cycleBag 7 a = bag ξ a 0 (seven 105)
    rw [seven_bag h (by decide), NineSites.read_first]
  refine ⟨717,by decide,by decide,_,_,NineSites.unused,?_⟩
  have hb := five_bag (a := -1) (b := 0) h e
  rw [← eq, Multiset.cons_inj_right, Multiset.cons_inj_right] at hb
  exact hb.symm

theorem signed_lists (h : IsPrimitiveRoot ξ 105) (e : ξ ^ 35 = root 3)
    (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) :
    ∃ n < 718, Fits ξ (rowBag A) n ∧ (n ≤ 700 ↔ rowSum A = -1) := by
  rcases sign with neg | pos
  · obtain ⟨a,b,eq⟩ := Triangles.inventory ho (least.symm ▸ Nat.minFac_dvd k) size legal neg
    have ha : a ∈ rowBag A := by simp [eq, Triangles.triangle]
    have hb : b ∈ rowBag A := by simp [eq, Triangles.triangle]
    obtain ⟨n,hn,w⟩ := realize_negative h e
      (letter_ne_zero ho.pos.ne' (letters_rowBag _ legal _ ha))
      (letter_ne_zero ho.pos.ne' (letters_rowBag _ legal _ hb))
    exact ⟨n,by omega,by rw [eq]; exact w,iff_of_true hn neg⟩
  obtain ⟨n,hi,hn,w⟩ := positive_list h e ho least size legal pos
  exact ⟨n,hn,w,iff_of_false (by omega) (by rw [pos]; norm_num)⟩

end ConductorDescent.Interval.Small.EightSites
