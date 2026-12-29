module

public import Cyc22DigitsLabelCentralFlatJetSparse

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

/-- Oriented difference of point masses at the two exchanged phase keys. -/
abbrev arrowPair (u v y z : F) :=
  spot (phaseKey u v y z) - spot (phaseKey u v z y)

/-- Weighted sum of oriented differences for the edges of a triple. -/
abbrev edgeBag (u v x y z : F) (A B C : ℤ) : CoeffRow :=
  multiple A (arrowPair u v y z) + multiple B (arrowPair u v z x) +
    multiple C (arrowPair u v x y)

theorem edge_mass (u v x y z : F) (A B C : ℤ) :
    massAt (edgeBag u v x y z A B C) = 0 := by
  simp only [edgeBag,map_add,mass_multiple]
  simp only [massAt,arrowPair,map_sub,pair_spot,sub_self,mul_zero,add_zero]

theorem edge_price (q : C22ProjectiveRoot) (u v : F) (y : Labels) (a : Vec ℤ) :
    priceAt q 1 (edgeBag u v (y 0) (y 1) (y 2) (a 0) (a 1) (a 2)) =
      br (embed3 a) (wave q y u) (wave q y v) := by
  simp only [edgeBag,map_add,price_multiple]
  simp only [priceAt,arrowPair,map_sub,pair_spot,one_mul,phaseKey,capWave_add,
    br,wave,embed3]
  ring

variable {u v x y z : F} {A B C : ℤ}

theorem edge_rotate (h : edgeBag u v x y z A B C = 0) :
    edgeBag u v y z x B C A = 0 := by
  rw [← h]
  unfold edgeBag
  rw [add_comm _ (multiple A _),← add_assoc]

theorem edge_first (h : edgeBag u v x y z A B C = 0)
    (p : Unpaired u v x y z) (n : Vacant u v x y z) : A = 0 := by
  have he := congrFun h (phaseKey u v y z)
  simpa [edgeBag,multiple,arrowPair,spot,p.1.symm,p.2.symm,n.1.symm,
    n.2.1.symm,n.2.2.symm] using he

theorem edge_last (h : edgeBag u v x y z A B C = 0)
    (p : Unpaired u v x z y) (n : Vacant u v x z y) : A = 0 := by
  have he := congrFun h (phaseKey u v z y)
  simpa [edgeBag,multiple,arrowPair,spot,p.1.symm,p.2.symm,n.1.symm,
    n.2.1.symm,n.2.2.symm] using he

/-- An axis needs no midpoint restriction. If more than one
coefficient participates the no-midpoint branch isolates one
of the two orientations of every edge. -/
theorem edge_vanish (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hh : (3*x ≠ x+y+z ∧ 3*y ≠ x+y+z ∧ 3*z ≠ x+y+z) ∨ (A ≠ 0 → B = 0 ∧ C = 0))
    (he : edgeBag u v x y z A B C = 0) : A = 0 := by
  have hn := cross_vacant hu hv hd hxy hxz hyz
  rcases Or.symm hh with ha | ⟨hx,hy,hz⟩
  · by_contra h
    obtain ⟨rfl,rfl⟩ := ha h
    have hf := congrFun he (phaseKey u v y z)
    apply h
    simpa [edgeBag,multiple,arrowPair,spot,hn.1.symm] using hf
  rcases isolated hu hv hxy hxz hx hy hz with h | h
  · exact edge_first he h hn
  exact edge_last he h (cross_vacant hu hv hd hxz hxy hyz.symm)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
