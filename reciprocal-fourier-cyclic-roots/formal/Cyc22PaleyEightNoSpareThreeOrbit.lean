module

public import Cyc22PaleyEightNoSpareThreeRatio

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

namespace ThreeCut

open SevenOne.Balanced

theorem from_three {D : Keys} {x y z : F} (d : D = {x,y,z})
    (a : x ≠ 0) (h : x+y+z = 0) (t : y = 3*x) :
    ∃ l : F, l ≠ 0 ∧ D = band 0 l {-1,-3,4} := by
  refine ⟨-x,neg_ne_zero.mpr a,?_⟩
  rw [d,band,Finset.image_insert,Finset.image_insert,Finset.image_singleton]
  have e : 0 + -x * (-1) = x := by ring
  have f : 0 + -x * (-3) = y := by rw [t]; ring
  have g : 0 + -x * 4 = z := by linear_combination t - h
  rw [e,f,g]

/-- Every centered triple avoiding zero lies in this one multiplicative
orbit, without sorting or enumerating field triples. -/
theorem triple_orbit {D : Keys} (d : D.card = 3) (z : (∑ x ∈ D, x) = 0)
    (n : (0 : F) ∉ D) : ∃ l : F, l ≠ 0 ∧ D = band 0 l {-1,-3,4} := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < D.card by rw [d]; decide)
  have two : (D.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx,d]
  obtain ⟨y,w,yw,k⟩ := Finset.card_eq_two.mp two
  have off : x ∉ ({y,w} : Keys) := by rw [← k]; exact Finset.notMem_erase _ _
  have xy : x ≠ y := fun h => off (Finset.mem_insert.mpr (Or.inl h))
  have xw : x ≠ w :=
    fun h => off (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
  have shape : D = {x,y,w} := by rw [← k,Finset.insert_erase hx]
  rw [shape] at n z
  rw [Finset.sum_insert off,Finset.sum_insert (show y ∉ ({w} : Keys) by simpa using yw),
    Finset.sum_singleton,← add_assoc] at z
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
  have a : x ≠ 0 := Ne.symm n.1
  have b : y ≠ 0 := Ne.symm n.2.1
  have c : w ≠ 0 := Ne.symm n.2.2
  rcases some_three a b c xy xw yw z with h | h | h | h | h | h
  · exact from_three shape a z h
  · exact from_three (x := y) (y := x) (z := w)
      (by rw [shape,Finset.insert_comm]) b
      (by linear_combination z) h
  · exact from_three (x := x) (y := w) (z := y)
      (by rw [shape]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,
        or_comm]) a (by linear_combination z) h
  · exact from_three (x := w) (y := x) (z := y)
      (by rw [shape]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,
        or_comm,or_left_comm]) c (by linear_combination z) h
  · exact from_three (x := y) (y := w) (z := x)
      (by rw [shape]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,
        or_comm,or_left_comm]) b (by linear_combination z) h
  exact from_three (x := w) (y := y) (z := x)
    (by rw [shape]; ext; simp only [Finset.mem_insert,Finset.mem_singleton,
      or_comm,or_left_comm]) c (by linear_combination z) h

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
