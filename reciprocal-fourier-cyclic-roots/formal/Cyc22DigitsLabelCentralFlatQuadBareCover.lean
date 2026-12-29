module

public import Cyc22DigitsLabelCentralFlatQuadBareUnpin
public import Cyc22DigitsLabelCentralFlatQuadEightRemoved
public import Cyc22DigitsLabelCentralFlatQuadArrayProof

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

theorem cloud0_unique {i : Fin 4} (hh : cloud i = cloud 0) : i = 0 := by
  have hu := congrArg positions hh
  revert hu
  fin_cases i <;> decide

theorem front_in (hr : Recovered p) (hp : p ∈ sectorMasks q 6) : p ∈ flagFront := by
  obtain ⟨b,c,x,a,w,d,N,i,t,ha,hd,hf,rfl⟩ := hr
  have hz := physical_edge hd (slope_unit ha) hf hp
  obtain ⟨hs,hY,hT⟩ := survivors hf hz
  have hi := cloud0_unique hY
  subst i t
  rcases hs with rfl|rfl
  · exact Finset.mem_image.mpr ⟨(false,(x,a),b,c,w,d),bare_input.mpr ⟨ha,hd⟩,rfl⟩
  exact Finset.mem_image.mpr ⟨(true,(x,a),b,c,w,d),bare_input.mpr ⟨ha,hd⟩,rfl⟩

theorem bare_upper (q : C22ProjectiveRoot) : bareSix q ⊆ flagFront ∪ flagBack := by
  intro p hp
  have hm := (Finset.mem_filter.mp hp).1
  rcases bare_recover hp with h|h
  · exact Finset.mem_union.mpr (.inl (front_in h hm))
  exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
    ⟨other p,front_in h (other_sector hm),other_twice p⟩))

theorem front_actual (q : C22ProjectiveRoot) (hp : p ∈ flagFront) :
    p ∈ bareSix q ∧ lineBin q p = (0,1) ∧ lineBin q (other p) = (0,0) := by
  obtain ⟨⟨z,⟨x,a⟩,b,c,w,d⟩,hm,rfl⟩ := Finset.mem_image.mp hp
  have ha : a ∈ slopes (shapeIndex 0) := (bare_input.mp hm).1
  have hd : d ≠ 0 := (bare_input.mp hm).2
  have hs : bareFlag z = flags 3 ∨ bareFlag z = flags 4 := by cases z <;> decide
  obtain ⟨h,_,hx,hx'⟩ := anchored_read q b c x w (slope_unit ha) hd hs
  exact ⟨Finset.mem_filter.mpr ⟨h,release_signs hd (flag_clean z) w c⟩,hx,hx'⟩

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
