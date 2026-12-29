module

public import Cyc22DigitsLabelCentralFlatJetDuoDisjoint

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

/-- Labels, not quotient classes: the chart presents two
ordered shores, with order inside each mask forgotten only
when taking Sites or an unordered pair. -/
structure DuoPlate where
  /-- First three labels of the double-marked configuration. -/
  y : Labels
  /-- Second three labels of the double-marked configuration. -/
  t : Labels
  /-- First upper mark of the paired configuration. -/
  u : F
  /-- Second upper mark of the paired configuration. -/
  v : F
  /-- First distinguished gap site. -/
  h : F
  /-- Second distinguished gap site. -/
  k : F
  /-- Unmarked keys accompanying the four distinct special sites. -/
  N : Keys

namespace DuoPlate

/-- Clean label triples with a valid double marking outside the keys. -/
abbrev Cleanly (X : DuoPlate) :=
  Clean X.y ∧ Clean X.t ∧ Duo X.u X.v X.h X.k X.N

/-- Vanishing of the entire signed double-marking coefficient row. -/
abbrev Silent (X : DuoPlate) :=
  signedDuo X.N X.y X.t X.u X.v X.h X.k = 0

/-- Unordered set of the two upper marks. -/
abbrev marks (X : DuoPlate) : Keys := {X.u,X.v}
/-- Unordered set of the two distinguished gap sites. -/
abbrev gaps (X : DuoPlate) : Keys := {X.h,X.k}

/-- Oriented pair of the two-triple row mask and double-marked column. -/
abbrev face (X : DuoPlate) (b c : Bool) : Masks :=
  (pairedRow b (Sites X.t) (Sites X.y),duoColumn c X.u X.v X.h X.k X.N)

/-- Interchange of the two triples and the two pairs of marks. -/
abbrev mirror (X : DuoPlate) : DuoPlate := ⟨X.t,X.y,X.h,X.k,X.u,X.v,X.N⟩

/-- Equality of the two label sets, mark sets, gap sets and remaining keys. -/
abbrev Same (X Z : DuoPlate) :=
  Sites X.y = Sites Z.y ∧ Sites X.t = Sites Z.t ∧
    X.marks = Z.marks ∧ X.gaps = Z.gaps ∧ X.N = Z.N

variable {X Z : DuoPlate} {q : C22ProjectiveRoot} {b c i j : Bool}

theorem rank (X : DuoPlate) (q : C22ProjectiveRoot) (b c : Bool) (hs : X.Cleanly) :
    (c22OrderedFourierMinor q (X.face b c).1 (X.face b c).2).rank = 10 ↔ X.Silent :=
  duo_rank_iff q b c hs.1 hs.2.1 hs.2.2

theorem mirror_face (X : DuoPlate) (b c : Bool) :
    other (X.face b c) = X.mirror.face (!b) (!c) := by
  rw [face,other]
  simp only [paired_swap,duo_other]

theorem Cleanly.mirror (hs : X.Cleanly) : X.mirror.Cleanly :=
  ⟨hs.2.1,hs.1,hs.2.2.flip⟩

theorem mirror_silent (q : C22ProjectiveRoot) (hs : X.Cleanly) :
    X.mirror.Silent ↔ X.Silent := by
  rw [← rank _ q (!true) (!true) hs.mirror,← rank _ q true true hs,← mirror_face]
  have he := eleven_compl q (three_data true (three_keys hs.2.1) (three_keys hs.1)).1
    (hs.2.2.data true).1
  exact iff_of_eq (congrArg (fun n : ℕ => n = 10) he)

theorem gate (q : C22ProjectiveRoot) (b c : Bool) (hs : X.Cleanly) (n : Fin 8) :
    X.face b c ∈ sectorMasks q n ↔
      X.Silent ∧ (if X.N.card = 2 then (3 : Fin 8) else 4) = n := by
  obtain ⟨hu,hb⟩ := three_data b (three_keys hs.2.1) (three_keys hs.1)
  obtain ⟨hv,he,hr⟩ := hs.2.2.data c
  have hl := hs.2.2.low
  have hh := hs.2.2.high
  have hc : X.N.card + 2 = 4 ↔ X.N.card = 2 := by omega
  rw [face,sector_mem]
  simp only [sector,hu,hb,hv,he,hr,hc,duo_rank_iff q b c hs.1 hs.2.1 hs.2.2,
    ite_eq_right (by decide : ¬(3 : ℕ) = 2),ite_true,ite_eq_right (by decide : ¬(2 : ℕ) < 2),
    true_and]
  have ht : (2 : ℕ) ≤ 3 := by decide
  have hu' : 3 < X.N.card+2 := by omega
  have hv' : X.N.card+2 ≤ 5 := by omega
  have hd : (2 : ℕ) < 3 := by decide
  simp only [ht,hu',hv',hd,true_and]

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
