module

public import Cyc22PaleyEightNoSpareTwoSecond

public section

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

namespace TwoCut

open FiveCut FourCut

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
  {x y : Quartet} {h t : F}

/-- Both triple equations are read from the same outer quartet. The
sole inner key has opposite sign and belongs to neither triple. -/
theorem Fixed.probes (f : Fixed q X Y C D A B h)
    (hx : Separated x) (hy : Separated y) (ix : positions x = X)
    (iy : positions y = Y) (k : t ∈ D \ C) :
    ∃ a b c d : F, t ≠ a ∧ t ≠ b ∧ t ≠ c ∧ t ≠ d ∧ Probes x y h a b c d t := by
  obtain ⟨⟨a,l⟩,hn,r⟩ := quartet f.toActive.outer
  change a ∉ Sites l ∧ Clean l at hn
  change insert a (Sites l) = C \ D at r
  have p : a ∈ C \ D := by rw [← r]; exact Finset.mem_insert_self _ _
  have s : ∀ i, l i ∈ C \ D :=
    fun i => by rw [← r]; exact Finset.mem_insert_of_mem (in_sites l i)
  have n : ∀ i, a ≠ l i :=
    fun i j => hn.1 (j.symm ▸ in_sites l i)
  have z : ∀ {v}, v ∈ C \ D → t ≠ v :=
    fun {v} u e => (Finset.mem_sdiff.mp k).2 (e.symm ▸ (Finset.mem_sdiff.mp u).1)
  refine ⟨a,l 0,l 1,l 2,z p,z (s 0),z (s 1),z (s 2),?_⟩
  exact ⟨⟨n 0,n 1,hn.2.1⟩,⟨n 0,n 2,hn.2.2.1⟩,hn.2.2.2,
    f.balance hx hy ix iy k p (s 0) (s 1),f.balance hx hy ix iy k p (s 0) (s 2)⟩

/-- These two data are independent of the column inclusion used for
the earlier three-common-key case. -/
theorem Fixed.totals (f : Fixed q X Y C D A B h) :
    tot X + tot Y + tot (missing X Y) = 0 := by
  rw [← tot_full]
  simp only [tot,Seven.Low.total,missing,← Finset.sum_union f.dis,Finset.sum_add_sum_compl]

end TwoCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
