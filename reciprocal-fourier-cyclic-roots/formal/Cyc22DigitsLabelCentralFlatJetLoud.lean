module

import Cyc22DigitsLabelCentralFlatQuadLowPrice
public import Cyc22DigitsLabelCentralFlatJetEdges

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Unwind
  renaming low_zero_of_mass_price → coin_zero

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Absence of a middle site or support on at most one coordinate. -/
abbrev SafeWord (y : Labels) (a : Vec ℤ) : Prop :=
  NoMiddle y ∨ ∀ i j, a i ≠ 0 → j ≠ i → a j = 0

/-- Absence of a middle site or alignment of the ray with a coordinate axis. -/
abbrev RowSafe (y : Labels) (r s : F) : Prop :=
  NoMiddle y ∨ ∃ i, axle (ray y r s) (basisSlot i) = 0

variable {u v r s h t x : F} {y : Labels} {a : Vec ℤ}

theorem SafeWord.read (hs : SafeWord y a) (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i)
    (e : y i+y j+y k = total y) :
    (3*y i ≠ y i+y j+y k ∧ 3*y j ≠ y i+y j+y k ∧ 3*y k ≠ y i+y j+y k) ∨
      (a i ≠ 0 → a j = 0 ∧ a k = 0) := by
  rcases hs with h | h
  · left
    rw [e]
    exact ⟨h i,h j,h k⟩
  exact Or.inr (fun hn => ⟨h i j hn hj,h i k hn hk⟩)

theorem edge_clean (q : C22ProjectiveRoot) (hy : Clean y)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (hs : SafeWord y a) (ha : embed3 a ≠ 0) :
    br (embed3 a) (wave q y u) (wave q y v) ≠ 0 := by
  intro e
  have he := coin_zero q (edge_mass u v (y 0) (y 1) (y 2) (a 0) (a 1) (a 2))
    ((edge_price q u v y a).trans e)
  apply ha
  rw [embed_flat]
  exact ⟨edge_vanish hu hv hd hy.1 hy.2.1 hy.2.2
      (hs.read 0 1 2 (by decide) (by decide) rfl) he,
    edge_vanish hu hv hd hy.2.2 hy.1.symm hy.2.1.symm
      (hs.read 1 2 0 (by decide) (by decide) (by unfold total; ring)) (edge_rotate he),
    edge_vanish hu hv hd hy.2.1.symm hy.2.2.symm hy.1
      (hs.read 2 0 1 (by decide) (by decide) (by unfold total; ring))
      (edge_rotate (edge_rotate he))⟩

/-- Integer trace of character signs at the three displaced labels. -/
abbrev ownTrace (y : Labels) : Trace := fun x i => intTone (y i - x)

theorem own_honest (y : Labels) : Honest y (ownTrace y) :=
  fun x => funext fun i => intTone_cast (y i - x)

theorem RowSafe.safe (hs : RowSafe y r s) : SafeWord y (zRay (ownTrace y) r s) := by
  rcases hs with hp | ⟨l,hl⟩
  · exact Or.inl hp
  have hz (i : Fin 3) (hi : i ≠ l) : zRay (ownTrace y) r s i = 0 := by
    have he : ray y r s i = 0 := by
      simpa [basisSlot,hi.symm] using axle_minors hl i l
    rw [← (own_honest y).line] at he
    exact Int.cast_eq_zero.mp he
  refine Or.inr (fun i j hn hj => hz j ?_)
  intro he
  exact hn (hz i (fun e => hj (he.trans e.symm)))

/-- Every singleton remains live, including after moving
to a new actual carrier. The two frequencies are t−h and x−h. -/
theorem singleton_loud (q : C22ProjectiveRoot) (hy : Clean y)
    (hne : h ≠ t) (hh : x ≠ h) (ht : x ≠ t)
    (hs : RowSafe y r s) (hn : ray y r s ≠ 0) :
    train q h y (holeWord q h t y r s) x ≠ 0 := by
  have hd : t-h ≠ x-h := by
    intro e
    apply ht
    simpa only [sub_add_cancel] using congrArg (fun z => z+h) e.symm
  have hp := (own_honest y).line r s
  have he := edge_clean q hy (sub_ne_zero.mpr hne.symm) (sub_ne_zero.mpr hh)
    hd hs.safe (fun e => hn (hp.symm.trans e))
  rw [hp] at he
  rw [train,holeWord,axle_eval,← br_rotate (wave q y (x-h)) (ray y r s) (wave q y (t-h))]
  exact he

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
