module

public import ConductorDescent.Interval.ThirdPool
import ConductorDescent.Interval.DigitsExact

/-!
# Applying the three-fibre test to any group of order twenty-seven

The normalized pairs over the 49th roots coincide with those over the
seventh roots exactly when no nonconstant grade shape occurs. Choose the
quotient of order three before choosing independent left origins.
-/

public section

namespace ConductorDescent.Interval.Third

universe u v

open Boundary Finset Digits
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {p : Shape}

/-- Admissible rows with the fixed representative and a permissible lag convention. -/
@[expose]
def Occurs (G : Type u) [Group G] [Fintype G] (p : Shape) : Prop :=
  ∃ (a b : G → Fin 49) (ε : Bool), Oriented a b p ε

theorem Occurs.fibres (h : Occurs G p) (n : Fintype.card G = 27)
    (hp : p ∈ shapes) (nz : p ≠ ((0,0,0), (0,0,0))) :
    ∃ A B D E, Diagram A B D E p ∧ (read D p.1, read E p.2) ∈ pool p := by
  obtain ⟨a,b,ε,v⟩ := h
  obtain ⟨π,onto⟩ := Nine.third n
  obtain ⟨c,d,u,l,r⟩ := v.rebased onto
  obtain ⟨x,y⟩ := valid hp nz
  have eq := u.diagram n onto
  exact ⟨_,_,_,_,eq,pool_read eq x y l r⟩

theorem Occurs.nonempty (h : Occurs G p) (n : Fintype.card G = 27)
    (hp : p ∈ shapes) (nz : p ≠ ((0,0,0), (0,0,0))) : pool p ≠ [] := by
  obtain ⟨A,B,D,E,_,mem⟩ := h.fibres n hp nz
  exact List.ne_nil_of_mem mem

theorem counterexample (n : Fintype.card G = 27)
    (bad : normalizedPairs 49 G ≠ normalizedPairs 7 G) :
    ∃ p ∈ shapes, p ≠ ((0,0,0), (0,0,0)) ∧ Occurs G p := by
  have no := mt (equality_iff n).mpr bad
  by_contra none
  refine no fun a b h => ?_
  by_contra nz
  exact none (h.oriented n nz)

theorem Occurs.counter (h : Occurs G p) (n : Fintype.card G = 27)
    (hp : p ∈ shapes) (nz : p ≠ ((0,0,0), (0,0,0))) :
    normalizedPairs 49 G ≠ normalizedPairs 7 G := by
  obtain ⟨a,b,ε,v⟩ := h
  have ne : p.1.2.2 ≠ 0 := (valid hp nz).1.2.2.1
  have count := v.left.grades p.1.2.2
  have one : ∀ i : Fin 7, 1 * i = i := by decide
  simp only [counts, one, ne, ite_false, ite_true, add_zero] at count
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (sites (grade ∘ a) p.1.2.2).card by omega)
  have eq : grade (a x) = p.1.2.2 := (mem_filter.mp hx).2
  exact fun same => ne (eq.symm.trans (((equality_iff n).mp same a _ v.original x).1))

end ConductorDescent.Interval.Third
