module

public import Cyc22DigitsLabelCentralFlatJetCanvas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- A carrier, a display anchor, the first support statistic
and its multiplicity in actual unordered omissions. -/
structure Plaque where
  /-- Selected set of residues attached to the record. -/
  keys : Keys
  /-- Reference residue for the normal or chord calculation. -/
  anchor : F
  /-- Recorded loss for the set and its coordinate degeneracies. -/
  loss : ℕ
  /-- Number of ways recorded for the chosen residue set. -/
  ways : ℕ

/-- Line record extending the anchor data by a peer and incidence bit. -/
structure LinePlaque extends Plaque where
  /-- Second site defining the line with the anchor. -/
  peer : F
  /-- Flag recording whether the peer is in the normal fibre. -/
  onC : Bool

/-- Indices of nonzero entries of an integer vector. -/
abbrev zSlots (x : Vec ℤ) :=
  (Finset.univ : Finset (Fin 3)).filter (fun i => x i ≠ 0)

/-- Coordinate axes with nonzero cross product against the integer vector. -/
abbrev zAxes (x : Vec ℤ) :=
  (Finset.univ : Finset (Fin 3)).filter (fun i => ¬flat3 (axle x (zSlot i)))

/-- Residues satisfying the specified integer trace pairing. -/
abbrev zFibre (k : Trace) (r : F) :=
  (Finset.univ : Keys).filter (fun x => act (k x) (zNormal k r) = 0)

/-- Sites with vanishing integer cross product along the chord. -/
abbrev zChord (k : Trace) (r s : F) :=
  (Finset.univ : Keys).filter (fun x => flat3 (axle (zRay k r s) (zRay k r x)))

/-- Exact checks refer to position sets, not distinct values. -/
abbrev CTest (k : Trace) (p : Plaque) : Prop :=
  ¬flat3 (zNormal k p.anchor) ∧ zFibre k p.anchor = p.keys ∧
  p.keys.card - 3 + (3-(zSlots (zNormal k p.anchor)).card) = p.loss ∧
  p.keys.card.choose 3 = p.ways

/-- Chord, loss, incidence and multiplicity tests for an integer line record. -/
abbrev RTest (k : Trace) (p : LinePlaque) : Prop :=
  ¬flat3 (zRay k p.anchor p.peer) ∧ zChord k p.anchor p.peer = p.keys ∧
  p.keys.card - 3 + (3-(zAxes (zRay k p.anchor p.peer)).card) = p.loss ∧
  (act (k p.peer) (zNormal k p.anchor) = 0 ↔ p.onC = true) ∧
  p.keys.card.choose 3 = p.ways

theorem embed_slots (x : Vec ℤ) : activeSlots (embed3 x) = zSlots x := by
  ext i
  rw [slot_mem,zSlots,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  change (x i : ℂ) ≠ 0 ↔ x i ≠ 0
  exact not_congr Int.cast_eq_zero

theorem embed_axes (x : Vec ℤ) : raySlots (embed3 x) = zAxes x := by
  classical
  ext i
  simp only [raySlots,zAxes,Finset.mem_filter,Finset.mem_univ,true_and,
    ne_eq,← embed_slot,← embed_axle,embed_flat]

variable {y : Labels} {k : Trace}

theorem Honest.fibre (hk : Honest y k) (r : F) :
    normalSet y r = zFibre k r := by
  ext x
  rw [normal_mem,zFibre,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    ← hk x,← hk.direction r,← embed_act,Int.cast_eq_zero]

theorem Honest.chord (hk : Honest y k) (r s : F) :
    chord y r s = zChord k r s := by
  ext x
  rw [chord_mem,incident,zChord,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    ← hk.line r s,← hk.line r x,← embed_axle,embed_flat]

theorem Honest.column (hk : Honest y k) {p : Plaque} (hp : CTest k p) :
    CProof y p.keys p.loss ∧ p.keys.card.choose 3 = p.ways := by
  obtain ⟨hn,he,hl,hw⟩ := hp
  refine ⟨⟨p.anchor,?_,(hk.fibre _).trans he,?_⟩,hw⟩
  · rw [← hk.direction p.anchor]
    exact mt (embed_flat _).mp hn
  · rw [columnBill,hk.fibre,he,← hk.direction p.anchor,embed_slots,hl]

theorem Honest.row (hk : Honest y k) {p : LinePlaque} (hp : RTest k p) :
    RProof y p.keys p.loss p.onC ∧ p.keys.card.choose 3 = p.ways := by
  obtain ⟨hn,he,hl,hm,hw⟩ := hp
  refine ⟨⟨p.anchor,p.peer,?_,(hk.chord _ _).trans he,?_,(hk.matching _ _).trans hm⟩,hw⟩
  · rw [← hk.line p.anchor p.peer]
    exact mt (embed_flat _).mp hn
  · rw [rowBill,hk.chord,he,← hk.line p.anchor p.peer,embed_axes,hl]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
