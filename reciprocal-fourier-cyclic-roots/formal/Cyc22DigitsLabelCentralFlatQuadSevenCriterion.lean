module

public import Cyc22DigitsLabelCentralFlatQuadSevenReserve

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

/-- Predicted marking of every allowed affine image under the stated sector hypotheses. -/
abbrev Verdict (s : Tile) (u : Bool) :=
  ∀ {q : C22ProjectiveRoot}, Upper q → Neighbours q →
    Frame s.Y s.T s.D s.J → Accepted q s →
    ∀ (b c : Bool) (x w : F) {a d : F}, a ≠ 0 → d ≠ 0 →
      (marked q (s.image b c x a w d) ↔ u = true)

theorem selected_case (h : reserve s.D s.J ∈ s.J) : Verdict s false := by
  intro q _ hn f hp b c x w a d ha hd
  have hf := f.travel x w ha hd
  obtain ⟨A,B,hs⟩ := (hf.face_mem b c).mp (hp b c x w ha hd)
  have he := (hn hf hs).1
  rw [move_reserve f w hd,change_mem w hd] at he
  unfold marked Tile.image
  rw [hf.face_bin b c hs]
  exact iff_of_false (he h) (by decide)

/-- Permitted swap of a member of the last set for the reserved residue. -/
abbrev Choice (s : Tile) (j : F) :=
  j ∈ s.J ∧ reserve s.D s.J ∉ s.J ∧ (j ∈ s.D ↔ reserve s.D s.J ∈ s.D)

theorem response (hn : Neighbours q) (f : Frame s.Y s.T s.D s.J)
    (hp : Accepted q s) (hj : Choice s j)
    (b c : Bool) (x w : F) (ha : a ≠ 0) (hd : d ≠ 0) :
    marked q (s.image b c x a w d) ↔
      Singular q (changeKeys x a s.Y) (changeKeys x a s.T)
        (changeKeys w d s.D) (changeKeys w d (nextJ s j)) := by
  have hf := f.travel x w ha hd
  obtain ⟨A,B,hs⟩ := (hf.face_mem b c).mp (hp b c x w ha hd)
  have hh : reserve (changeKeys w d s.D) (changeKeys w d s.J) ∉ changeKeys w d s.J := by
    rw [move_reserve f w hd,change_mem w hd]
    exact hj.2.1
  have he := (hn hf hs).2 ((change_mem w hd).mpr hj.1) hh
  rw [move_reserve f w hd,move_adjacent w hd] at he
  unfold marked Tile.image
  rw [hf.face_bin b c hs]
  exact he

/-- Exclusion of the ordered mark pair and its reversal from all portraits. -/
abbrev OffList (r : ℕ × ℕ) :=
  ∀ i : Fin 41, r ≠ portrait i ∧ r ≠ (portrait i).swap

theorem no_tag {r : ℕ × ℕ} (h : OffList r) (k : Hand) : r ≠ (hand k).stamp := by
  unfold hand
  split
  · rw [Tile.flip_stamp,stamp_at]
    exact (h k.1).2
  rw [stamp_at]
  exact (h k.1).1

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
