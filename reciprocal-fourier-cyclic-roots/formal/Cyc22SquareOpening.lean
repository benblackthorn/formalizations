module

public import Cyc22SquareAperture

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

theorem swapped_test (p : Cell) (h : p.1.card=p.2.card) :
    firstTest p.swap ↔ secondTest p := by
  have a := (figures p.1).1
  have b := (figures p.2).1
  change (high p.1<high p.2 ∧ shared p.1<low p.2) ↔
    low p.2<low p.1 ∧ shared p.1<low p.2-(p.2.card-p.1.card)
  rw [Nat.sub_eq_zero_of_le h.ge, Nat.sub_zero]
  constructor
  · rintro ⟨e, f⟩
    exact ⟨by linarith, f⟩
  · rintro ⟨e, f⟩
    exact ⟨by linarith, f⟩

theorem has_price (p : Cell) :
    p ∈ paired selected ↔ p.1.card=p.2.card ∧ fires p := by
  rw [paired,Finset.mem_union,swap_mem,selected_iff,selected_iff,fires_cases]
  constructor
  · rintro (⟨e,a⟩|⟨e,b⟩)
    · exact ⟨e,.inl a⟩
    · have h : p.1.card=p.2.card := e.symm
      exact ⟨h,.inr ((swapped_test p h).mp b)⟩
  · rintro ⟨e,a|b⟩
    · exact .inl ⟨e,a⟩
    · exact .inr ⟨e.symm,(swapped_test p e).mpr b⟩

theorem selected_fits {p : Cell} (h : p ∈ selected) : fitsBoth p :=
  (fits_order ((selected_iff p).mp h).1.le).mpr (selected_fit h)

theorem inside : paired selected ⊆ squares := by
  intro p h
  refine (squares_read p).mpr ⟨?_,((has_price p).mp h).1⟩
  rw [paired,Finset.mem_union,swap_mem] at h
  exact h.elim selected_fits (fun b => (fits_swap p).mp (selected_fits b))

theorem separate : Disjoint selected (selected.image Prod.swap) := by
  apply Finset.disjoint_left.mpr
  intro p a b
  have l := ((selected_iff p).mp a).2.1
  have r : high p.1<high p.2 :=
    ((selected_iff p.swap).mp ((swap_mem p _).mp b)).2.1
  exact (Nat.lt_asymm l r).elim

end Regular

end Grading

end Cyc22.Rect
