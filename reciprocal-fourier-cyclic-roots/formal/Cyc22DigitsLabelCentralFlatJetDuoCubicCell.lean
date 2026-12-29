module

public import Cyc22DigitsLabelCentralFlatJetDuoHankel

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

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

variable {x y' z e : F} {g : Slope}

theorem Slope.at_cell (hx : x ∈ g.cell h k e) :
    (x+g.beta-e)*g.pol x = g.det := by
  obtain ⟨_,_,_,_,_,hp,he⟩ := Finset.mem_filter.mp hx
  rw [← he,Slope.key,sub_sub_cancel,fast_right hp]

theorem cell_pair (hx : x ∈ g.cell h k e) (hy : y' ∈ g.cell h k e) (hxy : x ≠ y') :
    x^2+x*y'+y'^2-e*(x+y')+g.beta*e-g.gamma = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
  calc
    _ = (x+g.beta-e)*g.pol x-(y'+g.beta-e)*g.pol y' := by unfold Slope.pol; ring
    _ = _ := by rw [Slope.at_cell hx,Slope.at_cell hy,sub_self,mul_zero]

/-- Any three distinct points in the fibre have sum e.
This binds the entire support; it is not a family of choices. -/
theorem cell_sum (hx : x ∈ g.cell h k e) (hy : y' ∈ g.cell h k e) (hz : z ∈ g.cell h k e)
    (ha : x ≠ y') (hb : x ≠ z) (hc : y' ≠ z) : x+y'+z = e := by
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hc)
  calc
    _ = (x^2+x*y'+y'^2-e*(x+y')+g.beta*e-g.gamma)-
        (x^2+x*z+z^2-e*(x+z)+g.beta*e-g.gamma) := by ring
    _ = _ := by rw [cell_pair hx hy ha,cell_pair hx hz hb,sub_self,mul_zero]

theorem cell_exact (hc : N.card = 3) (hs : N ⊆ g.cell h k e) :
    g.cell h k e = N := by
  refine le_antisymm ?_ hs
  obtain ⟨a,b,c,hab,hac,hbc,hN⟩ := Finset.card_eq_three.mp hc
  have ha := hs (show a ∈ N by rw [hN]; simp)
  have hb := hs (show b ∈ N by rw [hN]; simp)
  have hh := hs (show c ∈ N by rw [hN]; simp)
  intro r hr
  by_contra hn
  have ra : a ≠ r := fun h => hn (by rw [← h,hN]; simp)
  have rb : b ≠ r := fun h => hn (by rw [← h,hN]; simp)
  have he : r = c := add_left_cancel ((cell_sum ha hb hr hab ra rb).trans
    (cell_sum ha hb hh hab hac hbc).symm)
  exact hn (by rw [he,hN]; simp)

theorem Slope.Exact.complete (h₀ : g.Exact N h k) (hc : N.card = 3)
    (m : Duo 1 (-1) h k N) : g.cell h k (∑ a ∈ N, a) = N :=
  cell_exact hc (h₀.subset hc m)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
