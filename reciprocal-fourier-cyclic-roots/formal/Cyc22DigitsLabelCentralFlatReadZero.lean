module

public import Cyc22DigitsLabelCentralFlatPairBin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Only existence is used here. The keys within each two-set
are unordered; the later finite sum must not count their orders. -/
theorem zero_parameters (hm : (U,V) ∈ sectorMasks q 0) :
    ∃ b p s t y z,
      s ≠ t ∧ y ≠ z ∧ pairedRow b {s,t} {y,z} = U ∧ physicalColumn p = V ∧
      same y z t s ∧ lineBin q (U,V) = pairBin y z s := by
  obtain ⟨X,Y,b,hx,hy,hu,p,hv,_⟩ := zero_code hm
  have ht : (Xᶜ).card = 2 := by rw [Finset.card_compl,ZMod.card,hx]
  obtain ⟨s,t,hst,hT⟩ := Finset.card_eq_two.mp ht
  obtain ⟨y,z,hyz,hY⟩ := Finset.card_eq_two.mp hy
  have hr : pairedRow b {s,t} {y,z} = U := by
    rw [pairedRow,← hT,← hY,compl_compl,hu]
  rw [← hr,← hv] at hm
  have hs := (ordered_iff q b p hst hyz).mp hm
  exact ⟨b,p,s,t,y,z,hst,hyz,hr,hv,hs,by rw [← hr,← hv,pair_read q b p hst hyz hs]⟩

theorem price_zero (f : ℕ × ℕ → ℤ) (w : ℤ) (b : Bool) (p : ColumnCode)
    {s t y z : F} (hst : s ≠ t) (hyz : y ≠ z) (hs : same y z t s) :
    taggedPrice q f w (pairedRow b {s,t} {y,z},physicalColumn p) = f (pairBin y z s) := by
  classical
  simp only [taggedPrice,pair_read q b p hst hyz hs,
    ite_eq_right (pair_no_joint q b p hst hyz hs),add_zero]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
