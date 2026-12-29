module

public import Cyc22DigitsLabelCentralFlatQuadSevenCriterion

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

variable {s t : Tile} {a d x w v j g : F} {k : Hand}

/-- A miss is conclusive only through the independent upper
bound. The decoder first recovers the same actual masks. -/
theorem must_tag (hu : Upper q) (f : Frame Y T D J) (hs : Singular q Y T D J) :
    ∃ k : Hand, marks Y T D J = (hand k).stamp := by
  have hp := (f.face_mem true true).mpr hs
  rw [exact_cover hu,displayed_eq,Finset.mem_biUnion] at hp
  obtain ⟨k,_,hk⟩ := hp
  obtain ⟨⟨b,c,x,w,a,d⟩,hbox,he⟩ := Finset.mem_image.mp hk
  have ha : a ≠ 0 := allowed_unit (in_box.mp hbox).1
  have hd : d ≠ 0 := allowed_unit (in_box.mp hbox).2
  obtain ⟨_,_,hy,ht,hi,hj⟩ :=
    face_unique (b := b) (c := c) (b' := true) (c' := true)
      ((hand_frame k).travel x w ha hd) f he
  refine ⟨k,?_⟩
  rw [← (ready_all k).travel x w ha hd,hy,ht,hi,hj]

/-- Permitted neighbor with valid sizes and a mark pair outside the portrait list. -/
abbrev Miss (s : Tile) (j : F) (r : ℕ × ℕ) :=
  Choice s j ∧ (nextJ s j).card = 5 ∧
    2 ≤ (nextJ s j \ s.D).card ∧ (nextJ s j \ s.D).card ≤ 3 ∧
    HasSize (s.D ∩ nextJ s j) ∧ HasSize (s.D ∪ nextJ s j)ᶜ ∧
    marks s.Y s.T s.D (nextJ s j) = r ∧ OffList r

theorem missed_case {r : ℕ × ℕ} (h : Miss s j r) : Verdict s false := by
  intro q hu hn f hp b c x w a d ha hd
  obtain ⟨hh,hj,lo,hi,hk,hl,he,ho⟩ := h
  rw [response hn f hp hh b c x w ha hd]
  refine iff_of_false ?_ (by decide)
  intro hs
  have g : Frame s.Y s.T s.D (nextJ s j) := ⟨f.y,f.t,f.d,hj,lo,hi⟩
  obtain ⟨k,hm⟩ := must_tag hu (g.travel x w ha hd) hs
  have hy : HasSize s.Y := by rw [HasSize,f.y]; decide
  have ht : HasSize s.T := by rw [HasSize,f.t]; decide
  rw [move_marks hk hl hy ht x w ha hd,he] at hm
  exact no_tag ho k hm

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
