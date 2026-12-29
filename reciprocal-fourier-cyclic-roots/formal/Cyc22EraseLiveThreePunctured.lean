module

public import Cyc22EraseLiveThreeIntact

public section

/- On the punctured halves one arm already forces a forbidden phase.
   The scalar is the actual cold difference at the physical slot. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
open scoped BigOperators Classical
open Split.Dyad Probe

variable {q : ℂ} {R C : Finset G} {a : Bool} {t s : Triad}
  {f B D : Axis → ℂ} {b : ℂ}

theorem opening (seats : Seats R C) (w : View q a R t s f B D b)
    (v1 : (doubled R).card = 1) :
    slot a ∉ alone R ∧ 2 * core q a f (slot a) - b ≠ 0 := by
  obtain ⟨p,r⟩ := seats.pivot v1
  have row : 0 ∈ doubled R := by rw [p]; simp
  have hole : 1 ∈ missed R := by rw [r]; simp
  have even := (Finset.mem_filter.mp row).2.1
  have odd := (Finset.mem_filter.mp hole).2.2
  have out : slot a ∉ alone R := by
    intro h
    obtain ⟨no,yes⟩ := (Finset.mem_filter.mp h).2
    cases a
    · exact odd yes
    exact no even
  have bite : seenCold a R (slot a) := by
    cases a <;> simp [seenCold,slot,even,odd]
  have n := (w.lower _).mpr bite
  have base : B (slot a) = b := by rw [w.slots]; simp [coat,out]
  refine ⟨out,fun h => n ?_⟩
  rw [base,sub_eq_zero.mpr (sub_eq_zero.mp h).symm]

theorem puncture (hq : IsPrimitiveRoot q 22)
    (seats : Seats R C) (v1 : (doubled R).card = 1) (w : View q a R t s f B D b)
    (st : Separate t) (ss : Separate s) {d : Axis} (nd : d ≠ 0)
    (row : insert (slot a) (alone R) = arc (other a) d) : False := by
  obtain ⟨of',zero⟩ := basic w
  obtain ⟨out,light⟩ := opening seats w v1
  have sum := (total q a (other a) st of').trans (w.last v1)
  refine foreign_phase hq (matrix a d) t s ss sum light ?_
  intro j hj
  have e := read_raw hq w.slots w.readout j
  rw [zero j hj,raw_act hq] at e
  have r := on_three hq a (other a) d j nd st of'
  rw [w.last v1,sub_zero,← row,raw_act hq,Finset.sum_insert out] at r
  have ang : chi q (hand a (other a)*j) * chi q (-(hand a j)*slot a) = chi q (-j) := by
    rw [← chi_add hq]
    congr 1
    cases a <;> simp [hand,slot,other]
  rw [← r,← ang]
  have k : 2 * (∑ x ∈ alone R, chi q (-(hand a j)*x) * core q a f x) - 11*f j =
      0 - chi q (-(hand a j)*slot a)*b := by
    rw [eq_sub_iff_add_eq]
    exact e.symm
  calc
    _ = chi q (hand a (other a)*j) *
        (2*(chi q (-(hand a j)*slot a)*core q a f (slot a)) +
         (2 * (∑ x ∈ alone R, chi q (-(hand a j)*x) * core q a f x) - 11*f j)) := by ring
    _ = _ := by rw [k]; ring

/-- First four-key exceptional half configuration. -/
@[expose] def plus : Finset Axis := {3,4,5,9}
/-- Second four-key exceptional half configuration. -/
@[expose] def minus : Finset Axis := {3,7,8,9}

theorem punctured (hq : IsPrimitiveRoot q 22) (seats : Seats R C)
    (v1 : (doubled R).card = 1) (st : Separate t) (ss : Separate s)
    (right : View q false R t s f B D b) {g E J : Axis → ℂ} {z : ℂ}
    (left : View q true R s t g E J z)
    (row : alone R = plus ∨ alone R = minus) : False := by
  rcases row with h|h
  · exact puncture hq seats v1 right st ss (d:=1) (by decide) (by rw [h]; decide)
  exact puncture hq seats v1 left ss st (d:=-1) (by decide) (by rw [h]; decide)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Half
end
