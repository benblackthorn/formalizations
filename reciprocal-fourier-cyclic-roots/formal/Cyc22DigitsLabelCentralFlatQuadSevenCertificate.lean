module

public import Cyc22DigitsLabelCentralFlatQuadSevenTravel

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

open Unwind

variable {x a w d : F} {L M : Array11}

variable {s : Tile}

/-- No assertion outside the selected signs. A frequency that
has both signs contributes two constraints to this check. -/
abbrev Selected (s : Tile) (L M : Array11) (v : F) : Prop :=
  (v ∉ s.D → blankDigits (frequency L v + frequency M v)) ∧
  (v ∈ s.J → blankDigits (frequency L v - frequency M v))

/-- Four-site and five-site cardinality tests with a difference of two or three. -/
abbrev SitesOK (s : Tile) : Prop :=
  s.Y.card = 4 ∧ s.T.card = 4 ∧ s.D.card = 5 ∧ s.J.card = 5 ∧
  2 ≤ (s.J \ s.D).card ∧ (s.J \ s.D).card ≤ 3

/-- Mass and evaluation requirements on the two integer arrays for a tile. -/
abbrev RowsOK (s : Tile) (L M : Array11) (g : F) : Prop :=
  zeroMass L ∧ zeroMass M ∧
    (∀ u, u ∈ s.T → blankDigits (L u)) ∧
    (∀ u, u ∉ s.Y → blankDigits (M u)) ∧ ¬ blankDigits (M g)

/-- Frame with integer arrays and a gap satisfying all selected-site checks. -/
abbrev Ticket (s : Tile) :=
  Frame s.Y s.T s.D s.J ∧
    ∃ (L M : Array11) (g : F), RowsOK s L M g ∧ ∀ v, Selected s L M v

theorem give_ticket (hs : SitesOK s) {g : F} (hr : RowsOK s L M g)
    (hp : ∀ v, Selected s L M v) : Ticket s := by
  obtain ⟨hy,ht,hd,hj,lo,hi⟩ := hs
  exact ⟨⟨hy,ht,hd,hj,lo,hi⟩,L,M,g,hr,hp⟩

theorem Ticket.channel (h : Ticket s) (q : C22ProjectiveRoot)
    (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    Singular q (changeKeys x a s.Y) (changeKeys x a s.T)
      (changeKeys w d s.D) (changeKeys w d s.J) := by
  obtain ⟨_,L,M,g,⟨hl,hm,ht,hy,hg⟩,hp⟩ := h
  refine ⟨castWord q x a w d L,castWord q x a w d M,?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨i,hi⟩ := (changeEquiv x ha).surjective u
    change changeKey x a i = u at hi
    subst u
    rw [Finset.mem_compl,change_mem x ha]
    exact fun hi => hu ((cast_null q x w ha hd hl i).mpr ((digits_iff _).mp (ht i hi)))
  · intro u hu
    obtain ⟨i,hi⟩ := (changeEquiv x ha).surjective u
    change changeKey x a i = u at hi
    subst u
    rw [change_mem x ha]
    by_contra hi
    exact hu ((cast_null q x w ha hd hm i).mpr ((digits_iff _).mp (hy i hi)))
  · intro v hv
    obtain ⟨i,hi⟩ := (changeEquiv w hd).surjective v
    change changeKey w d i = v at hi
    subst v
    rw [Finset.mem_compl,change_mem w hd] at hv
    exact (cast_plus q x w ha hd hl hm i).mpr ((digits_iff _).mp ((hp i).1 hv))
  · intro v hv
    obtain ⟨i,hi⟩ := (changeEquiv w hd).surjective v
    change changeKey w d i = v at hi
    subst v
    rw [change_mem w hd] at hv
    exact (cast_minus q x w ha hd hl hm i).mpr ((digits_iff _).mp ((hp i).2 hv))
  rintro ⟨_,he⟩
  apply hg
  rw [digits_iff,← cast_null q x w ha hd hm g,he,Pi.zero_apply]

theorem Ticket.accept (h : Ticket s) (q : C22ProjectiveRoot) : Accepted q s := by
  intro b c x w a d ha hd
  exact ((h.1.travel x w ha hd).face_mem b c).mpr (h.channel q x w ha hd)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
