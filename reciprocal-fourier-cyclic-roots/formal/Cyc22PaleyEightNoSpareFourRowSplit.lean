module

public import Cyc22PaleyEightNoSpareFourRelations

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic renaming H → cut3

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {m : CentralFold.TripleJets.Labels}

theorem row_split (f : Normal X Y C D) (h : Holds q X Y C D)
    (hm : Clean m) (e : Sites m = missing X Y) :
    Flat X Y ∨ (tot X = 1 ∧ Sloped X Y ∧ powerAt Y m 2 ≠ 0) := by
  obtain ⟨b,c,d,left⟩ := factorize f.x
  obtain ⟨b',c',d',right⟩ := factorize f.y
  rw [f.other] at right
  obtain ⟨a,v,t⟩ := f.low_moments h hm e
  have l := concur f hm e a v left
  have r := recurrence_low right a v
  by_cases p : powerAt Y m 2 = 0
  · rw [p] at l r
    obtain ⟨s,u,z⟩ := flat_relation l r (second_or_third f hm e a v p)
    rw [s] at left
    rw [s,neg_zero,u,z] at right
    exact Or.inl ⟨b,c,d,d',left,right⟩
  rw [t p] at l r
  obtain ⟨s,z⟩ := sloped f left right l r p
  exact Or.inr ⟨s,z,p⟩

/-- Product constraint on *every* field element from the actual
assignment of the missing keys, not a separately supplied identity. -/
theorem full_product (f : Normal X Y C D) (hm : Clean m) (e : Sites m = missing X Y)
    {a b c d a' b' c' d' : F} (l : FourRoots X a b c d)
    (r : FourRoots Y a' b' c' d') (x : F) :
    cut3 (middle m) (base m) x * (cut4 a b c d x * cut4 a' b' c' d' x) = 0 := by
  by_cases t : x ∈ X ∪ Y
  · rcases Finset.mem_union.mp t with u | v
    · rw [(l x).mp u,zero_mul,mul_zero]
    rw [(r x).mp v,mul_zero,mul_zero]
  have z : x ∈ Sites m := by rw [e]; exact Finset.mem_compl.mpr t
  rw [(cubic_exact (f.center hm e) x).mp z,zero_mul]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
