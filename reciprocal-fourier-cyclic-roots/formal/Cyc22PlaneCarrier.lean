module

public import Cyc22PaleyAdjacentInput
public import Cyc22SquareNullity
public import Cyc22SquareKeys
public import Cyc22PaleySixFieldPascal

/-! The actual adjacent field, with ordered keys and the single missing frequency. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Membership of the original ordered pair in the plane field. -/
abbrev Member (q : C22ProjectiveRoot) (U V : Shore) : Prop :=
  (U, V) ∈ (majorSix q).filter (fun p => doubles p.2 = 0)

theorem details {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    U.card = 9 ∧ V.card = 10 ∧ majority U = 6 ∧ doubles V = 0 ∧ Fits (U, V) ∧
      (c22OrderedFourierMinor q U V).rank < U.card := by
  obtain ⟨p, hd⟩ := Finset.mem_filter.mp m
  obtain ⟨p, hm⟩ := Finset.mem_filter.mp p
  obtain ⟨hs, hf, hl⟩ := Finset.mem_filter.mp p
  obtain ⟨hu, hv⟩ := mem_shape.mp hs
  refine ⟨hu, hv, hm, hd, hf, ?_⟩
  rw [loss_sites] at hl
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  omega

theorem ordered_rows {U : Shore} (hs : U.card = 9) (hm : majority U = 6) :
    ((keys U 0).card = 6 ∧ (keys U 1).card = 3) ∨
      ((keys U 1).card = 6 ∧ (keys U 0).card = 3) := by
  have ht := key_total U
  have hc := key_majority U
  omega

theorem one_hole {V : Shore} (hv : V.card = 10) (hd : doubles V = 0) :
    ∃ h : F, (keys V 0 ∪ keys V 1)ᶜ = ({h} : Keys) := by
  have ht := key_sizes V
  have hc : (keys V 0 ∪ keys V 1).card = 10 := by omega
  apply Finset.card_eq_one.mp
  rw [Finset.card_compl, ZMod.card, hc]

theorem original_fault {q : C22ProjectiveRoot} {U V : Shore} (m : Member q U V) :
    SixField.Fault 6 3 (keys V 0) (keys V 1) := by
  obtain ⟨hu, hv, hm, hd, _, hr⟩ := details m
  have hvu := key_sizes V
  exact SixField.actual_fault (q := q) (U := U) (V := V) (a := 6) (b := 3)
    (by omega) hm.symm (by decide) (by omega) hr

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
