module

public import Cyc22ReversePaleyGrid

/-! Three sites force every signed column to be constant. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- The two residues have equal signs at every selected shift. -/
@[expose] def Twins (D : Keys) (x y : F) : Prop := ∀ t ∈ D, word x t = word y t

variable {q : C22ProjectiveRoot} {k : F} {E D : Keys} {w : Signal}

theorem SignedWord.three (h : SignedWord q k E D w) (hk : k ≠ 0) (he : E.card = 3)
    {x y : F} (hx : x ∈ E) (hy : y ∈ E) : Twins D x y := by
  intro t ht
  by_contra hn
  have hxy : x ≠ y := fun e => hn (congrArg (fun z => word z t) e)
  have hs : ({x,y} : Keys) ⊆ E := by
    intro e ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    exact hy
  obtain ⟨u,_,_,hu⟩ := last_member hs (by simp [he,hxy])
  let d := word x t - word y t
  have hd : d ≠ 0 := sub_ne_zero.mpr hn
  apply h.no_grid (u := u) hk hd
  intro z hz hi
  have hz' := hu z hz hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
  rcases hz' with rfl | rfl
  · refine ⟨_,(h.entry ht).diff (h.flat (word y t)),?_⟩
    intro e hae hie
    have hj := hu e hae hie
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [d,hxy.symm]
  refine ⟨_,(h.flat (word x t)).diff (h.entry ht),?_⟩
  intro e hae hie
  have hj := hu e hae hie
  simp only [Finset.mem_insert,Finset.mem_singleton] at hj
  rcases hj with rfl | rfl <;> simp [d,hxy]

/-- Difference of two Paley signs in a fixed column. -/
@[expose] def gap (x y t : F) : ℤ := word y t - word x t

/-- Two-by-two determinant of Paley sign differences. -/
@[expose] def area (x y z a b : F) : ℤ :=
  gap x y a * gap x z b - gap x z a * gap x y b

theorem SignedWord.gap_test (h : SignedWord q k E D w) (x : F) {a : F} (ha : a ∈ D) :
    Silent w (fun e => gap x e a) :=
  (h.entry ha).diff (h.flat (word x a))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
