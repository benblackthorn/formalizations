module

public import Cyc22EraseLiveThreeFilter

public section

/- Reorder key sets before any coefficient test. No invariance of a
   cofactor-pivot choice under permutation is assumed. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical

/-- Strict increase of the natural representatives in a triad. -/
@[expose] def Rise (s : Triad) : Prop := s.1.val < s.2.1.val ∧ s.2.1.val < s.2.2.val

theorem keys {x y : Axis} (ne : x ≠ y) : x.val ≠ y.val := by
  have k : ∀ a b : Axis, a.val = b.val → a = b := by decide
  exact fun h => ne (k x y h)

theorem increasing_pair (T : Finset Axis) (size : T.card = 2) :
    ∃ r : Dyad, r.1 ≠ r.2 ∧ r.1.val < r.2.val ∧ T = Triple.pair r := by
  obtain ⟨⟨u,v⟩,n,e⟩ := picked_pair T size
  change u ≠ v at n
  have d := keys n
  by_cases h : u.val < v.val
  · exact ⟨(u,v),n,h,e⟩
  refine ⟨(v,u),Ne.symm n,lt_of_le_of_ne (Nat.le_of_not_lt h) (Ne.symm d),?_⟩
  rw [e]
  ext z
  simp [Triple.pair,or_comm]

theorem increasing_three (T : Finset Axis) (size : T.card = 3) :
    ∃ s : Triad, Separate s ∧ Rise s ∧ T = Triple.triple s := by
  obtain ⟨⟨x,y,z⟩,sep,e⟩ := picked_three T size
  change x ≠ y ∧ x ≠ z ∧ y ≠ z at sep
  obtain ⟨xy,xz,yz⟩ := sep
  have a := keys xy
  have b := keys xz
  have c := keys yz
  rw [e]
  by_cases k : x.val < y.val
  · by_cases l : y.val < z.val
    · exact ⟨(x,y,z),⟨xy,xz,yz⟩,⟨k,l⟩,rfl⟩
    have d : z.val < y.val := lt_of_le_of_ne (Nat.le_of_not_lt l) (Ne.symm c)
    by_cases m : x.val < z.val
    · refine ⟨(x,z,y),⟨xz,xy,Ne.symm yz⟩,⟨m,d⟩,?_⟩
      ext j
      simp [Triple.triple,or_comm]
    have f : z.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt m) (Ne.symm b)
    refine ⟨(z,x,y),⟨Ne.symm xz,Ne.symm yz,xy⟩,⟨f,k⟩,?_⟩
    ext j
    simp [Triple.triple,or_comm,or_left_comm]
  have g : y.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt k) (Ne.symm a)
  by_cases l : x.val < z.val
  · refine ⟨(y,x,z),⟨Ne.symm xy,yz,xz⟩,⟨g,l⟩,?_⟩
    ext j
    simp [Triple.triple,or_left_comm]
  have f : z.val < x.val := lt_of_le_of_ne (Nat.le_of_not_lt l) (Ne.symm b)
  by_cases m : y.val < z.val
  · refine ⟨(y,z,x),⟨yz,Ne.symm xy,Ne.symm xz⟩,⟨m,f⟩,?_⟩
    ext j
    simp [Triple.triple,or_comm,or_left_comm]
  have d : z.val < y.val := lt_of_le_of_ne (Nat.le_of_not_lt m) (Ne.symm c)
  refine ⟨(z,y,x),⟨Ne.symm yz,Ne.symm xz,Ne.symm xy⟩,⟨d,g⟩,?_⟩
  ext j
  simp [Triple.triple,or_comm,or_left_comm]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
