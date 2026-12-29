module

public import Cyc22PaleyAdjacentInput
public import Cyc22SquareIncidence
public import Cyc22SquareNullity
public import Cyc22SquareKeys

/-! The literal complementary filter has exactly two column overlaps. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.C22PrimeNewton (bounded_roots)

attribute [local instance] primeFact

/-- Repeated pairs left after excluding a single doubled column residue. -/
@[expose] noncomputable def remainder (q : C22ProjectiveRoot) : Finset Masks :=
  (repeated q).filter fun p => ¬ doubles p.2 = 1

/-- Size and fit constraints on a nine-row, ten-column pair. -/
structure Actual (q : C22ProjectiveRoot) (p : Masks) : Prop where
  sizeU : p.1.card = 9
  sizeV : p.2.card = 10
  fits : Fits p
  maj : majority p.1 = 6
  defect : (c22OrderedFourierMinor q p.1 p.2).rank < p.1.card
  fault : SixField.Fault 6 3 (keys p.2 0) (keys p.2 1)
  common : (keys p.2 0 ∩ keys p.2 1).card = 2

theorem common_bound {C D : Keys} (h : SixField.Fault 6 3 C D) :
    (C ∩ D).card ≤ 2 := by
  obtain ⟨A, B, _, hb, hn, hp, hm⟩ := h
  by_contra hc
  apply hn
  apply bounded_roots hb (show 3 ≤ (C ∩ D).card by omega)
  intro i hi
  obtain ⟨hc, hd⟩ := Finset.mem_inter.mp hi
  have hz : 2 * B.eval i = 0 := by
    calc
      _ = (A.eval i + B.eval i) - (A.eval i - B.eval i) := by ring
      _ = 0 := by rw [hp i hc, hm i hd, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (by decide)

theorem actual {q : C22ProjectiveRoot} {p : Masks} (hp : p ∈ remainder q) :
    Actual q p := by
  simp only [remainder, repeated, majorSix, positiveSites, Finset.mem_filter, mem_shape] at hp
  obtain ⟨⟨⟨⟨⟨hu, hv⟩, hf, hl⟩, h6⟩, h0⟩, h1⟩ := hp
  rw [loss_sites q p] at hl
  have hd : (c22OrderedFourierMinor q p.1 p.2).rank < p.1.card := by omega
  have hi := key_inter p.2
  have hb := hf.1
  have ht := key_total p.2
  have he := Finset.card_union_add_card_inter (keys p.2 0) (keys p.2 1)
  have hcov : 6 ≤ (keys p.2 0 ∪ keys p.2 1).card := by omega
  have ha := SixField.actual_fault (a := 6) (b := 3)
    (by omega : 6 + 3 = p.1.card) h6.symm (by decide) hcov hd
  have hbound := common_bound ha
  exact ⟨hu, hv, hf, h6, hd, ha, by omega⟩

theorem back {q : C22ProjectiveRoot} {p : Masks}
    (hu : p.1.card = 9) (hv : p.2.card = 10) (hf : Fits p)
    (hm : majority p.1 = 6) (hd : doubles p.2 = 2)
    (hl : 0 < loss q (sites p)) : p ∈ remainder q := by
  simp only [remainder, repeated, majorSix, positiveSites, Finset.mem_filter, mem_shape]
  exact ⟨⟨⟨⟨⟨hu, hv⟩, hf, hl⟩, hm⟩, by omega⟩, by omega⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
