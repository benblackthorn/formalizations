module

public import Cyc22EraseLiveThreeGauss

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- On a complete Paley half the two β(c)'s are both nonzero by the
   *physical* signs at the omitted centre. No inferred cofactor support. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical
open Split.Dyad Probe

variable {q : ℂ} {R C : Finset G} {a : Bool} {t s : Triad}
  {f B D : Axis → ℂ} {b : ℂ} {c d : Axis}

theorem basic (w : View q a R t s f B D b) :
    Off t f ∧ (∀ j ∈ Triple.triple s, D j = 0) := by
  constructor
  · intro j out
    by_contra n
    exact out ((w.input j).mp n)
  intro j mem
  by_contra n
  exact (w.output j).mp n mem

theorem at_center (seats : Seats R C) (w : View q a R t s f B D b)
    (v0 : (doubled R).card = 0) (row : alone R = arc c d) (nd : d ≠ 0) :
    core q a f c ≠ 0 := by
  have free : c ∉ alone R := by
    rw [row]
    intro m
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp m
    have zero : d*x=0 := add_left_cancel (e.trans (add_zero c).symm)
    have x0 := (mul_eq_zero.mp zero).resolve_left nd
    exact (show (0 : Axis) ∉ squares by decide) (x0 ▸ hx)
  have no : c ∉ doubled R := by rw [Finset.card_eq_zero.mp v0]; simp
  have yes : c ∉ missed R := by
    rw [Finset.card_eq_zero.mp ((complementary R seats.row).2.trans v0)]
    simp
  have odd : od c ∉ R := by
    intro h
    by_cases k : ev c ∈ R
    · exact no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,h⟩)
    exact free (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k,h⟩)
  have even : ev c ∈ R := by
    by_contra z
    exact yes (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,odd⟩)
  have bite : seenCold a R c := by cases a <;> simp [seenCold,odd,even]
  have l := (w.lower c).mpr bite
  have z := w.none (fun e => (by decide : (0:ℕ) ≠ 1) (v0.symm.trans e))
  intro h
  apply l
  rw [w.slots]
  simp [coat,free,z,h]

theorem full_eq (hq : IsPrimitiveRoot q 22)
    (w : View q a R t s f B D b) (st : Separate t)
    (v0 : (doubled R).card = 0) (row : alone R = arc c d) (nd : d ≠ 0) :
    ∀ j ∈ Triple.triple s, tau q *
      tr (matrix a d j t.1) (matrix a d j t.2.1) (matrix a d j t.2.2)
        (column q a c f t.1) (column q a c f t.2.1) (column q a c f t.2.2) =
      column q a c f t.1 + column q a c f t.2.1 + column q a c f t.2.2 := by
  intro j hj
  obtain ⟨of',zero⟩ := basic w
  have e := read_raw hq w.slots w.readout j
  rw [zero j hj,row,w.none (fun e => (by decide : (0:ℕ) ≠ 1) (v0.symm.trans e)),
    mul_zero,add_zero] at e
  have r := on_three hq a c d j nd st of'
  rw [← e,mul_zero] at r
  rw [total q a c st of']
  exact sub_eq_zero.mp r.symm

theorem intact (hq : IsPrimitiveRoot q 22)
    (seats : Seats R C) (v0 : (doubled R).card = 0) (row : alone R = arc c d) (nd : d ≠ 0)
    (st : Separate t) (ss : Separate s)
    (right : View q false R t s f B D b) {g E J : Axis → ℂ} {z : ℂ}
    (left : View q true R s t g E J z) : False := by
  have p := at_center seats right v0 row nd
  have r := at_center seats left v0 row nd
  rw [← total q false c st (basic right).1] at p
  rw [← total q true c ss (basic left).1] at r
  refine common_phase hq (matrix false d) t s p r (full_eq hq right st v0 row nd) ?_
  have trans (x y : Axis) : matrix false d x y = matrix true d y x := by
    change sign (d*(y-x)) = sign (-d*(x-y))
    rw [show -d*(x-y)=d*(y-x) by ring]
  intro j hj
  rw [trans,trans,trans]
  exact full_eq hq left ss v0 row nd j hj

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
