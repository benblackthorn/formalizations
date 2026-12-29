module

public import Cyc22PaleyBandSixUpperRimSelectors
public import Cyc22PaleyBandSixUpperReturnRows
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Rim

open Tied

variable {M P : Keys} {a b c d A B : F} {f g : Tape}

theorem peel_zero (h : Quintic M 0 a 0 c 0) {x : F} (hx : x ∈ M) (hn : x ≠ 0) :
    x^4 = 0*x^3-a*x^2-0*x-c := by
  apply mul_left_cancel₀ hn
  calc
    _ = x^5 := by ring
    _ = _ := by rw [h x hx]; ring

theorem fifth_site (hm : M.card = 5) (h : Quintic M 0 a 0 c 0) : 0 ∈ M := by
  by_contra he
  have t := quartic_cut hm c 0 a 0 1 (by
    intro x hx
    have hn : x ≠ 0 := fun e => he (e ▸ hx)
    rw [peel_zero h hx hn]
    ring)
  exact one_ne_zero t.2.2.2.2

theorem crown_entry (z : F) {d : F} (hd : d ≠ 0) (r : Bool)
    (hm : M.card = 5) (h : Quintic M 0 a 0 c 0) :
    facing (arcs z d M) {z} r ∈ Finset.univ.image crown := by
  have he := fifth_site hm h
  have hh : (M.erase 0).card = 4 := by rw [Finset.card_erase_of_mem he,hm]
  have hp : Quartic (M.erase 0) 0 a 0 c := by
    intro x hx
    obtain ⟨hn,ht⟩ := Finset.mem_erase.mp hx
    exact peel_zero h ht hn
  obtain ⟨i,hi⟩ := Return.arms_at z hd hh hp
  have ho : arcs z d M = insert z (arms z i.val.1 i.val.2) := by
    calc
      _ = arcs z d (insert 0 (M.erase 0)) := by rw [Finset.insert_erase he]
      _ = insert (z+0*d) (arcs z d (M.erase 0)) := by rewrite [arcs,Finset.image_insert]; rfl
      _ = _ := by rw [zero_mul,add_zero,hi]
  rw [ho]
  exact Finset.mem_image.mpr ⟨(z,r,i),Finset.mem_univ _,rfl⟩

end Rim

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
