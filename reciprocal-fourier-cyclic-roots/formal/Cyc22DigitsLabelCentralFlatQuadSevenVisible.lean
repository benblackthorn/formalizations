module

public import Cyc22DigitsLabelCentralFlatQuadSevenPhysical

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

/-- Line bin with zero first entry and unit second entry. -/
abbrev marked (q : C22ProjectiveRoot) (p : Masks) := lineBin q p = (0,1)

/-- Sector-seven masks with the marked line bin. -/
@[expose] def defects (q : C22ProjectiveRoot) : Finset Masks :=
  (sectorMasks q 7).filter fun p => lineBin q p = (0,1)

theorem mem_defects : p ∈ defects q ↔ p ∈ sectorMasks q 7 ∧ marked q p :=
  Finset.mem_filter

theorem visible_split (hv : Visibility q) (hp : p ∈ sectorMasks q 7) :
    (lineBin q p = (0,0) ∨ marked q p) ∧
    (marked q p → lineBin q (other p) = (0,0)) := by
  obtain ⟨b,c,Y,T,D,J,h,hs,rfl⟩ := enter hp
  obtain ⟨C,E,w'⟩ := h.paired hs
  obtain ⟨A,B,w⟩ := hs
  unfold marked
  rw [face_swap,h.face_bin b c w,h.swap.face_bin (!b) (!c) w']
  exact ⟨(hv h w).1,fun e => (hv h w).2 e w'⟩

/-- One marginal condition is insufficient to determine the
joint term. Subtract the switched mark on this very pair. -/
theorem price_split (hv : Visibility q) (hp : p ∈ sectorMasks q 7)
    (f : Tariff) (z : ℤ) :
    taggedPrice q f z p = f (0,0) + z +
      (if lineBin q p = (0,1) then f (0,1) - f (0,0) - z else 0) -
      (if lineBin q (other p) = (0,1) then z else 0) := by
  classical
  obtain ⟨hf,hx⟩ := visible_split hv hp
  have hg := (visible_split hv (other_sector hp)).1
  unfold marked at hf hg hx
  have hj : Joint q p ↔ lineBin q p = (0,0) ∧ lineBin q (other p) = (0,0) :=
    and_congr (live_sector hp) (live_sector (other_sector hp))
  simp only [taggedPrice,hj]
  rcases hf with hf|hf
  · rcases hg with hg|hg <;> simp [hf,hg]
  simp [hf,hx hf]

theorem switch_sum (g : Masks → ℤ) (q : C22ProjectiveRoot) :
    (∑ p ∈ sectorMasks q 7, g (other p)) = ∑ p ∈ sectorMasks q 7, g p := by
  refine Finset.sum_bij (fun p _ => other p) (fun p h => other_sector h) ?_ ?_ ?_
  · intro p _ p' _ h
    simpa only [other_twice] using congrArg other h
  · intro p h
    exact ⟨other p,other_sector h,other_twice p⟩
  exact fun _ _ => rfl

theorem tally_single (q : C22ProjectiveRoot) (a : ℤ) :
    (∑ p ∈ sectorMasks q 7, if lineBin q p = (0,1) then a else 0) =
    (defects q).card * a := by
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; rfl

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
