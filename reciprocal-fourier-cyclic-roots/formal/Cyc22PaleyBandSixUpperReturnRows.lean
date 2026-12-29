module

import Cyc22BandEightConstantRowsShore
public import Cyc22PaleyBandSixUpperEvenRoots
public import Cyc22PaleyBandSixLabels
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming different → nonopposite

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

namespace Return

theorem wings (s : F) {d x : F} (hd : d ≠ 0) (hx : x ≠ 0) :
    ∃ i, fourWings s i = {s+x*d,s+(-x)*d} := by
  apply four_pair_of
  · exact fun e => nonopposite hx (affine_inj s hd e)
  · ring

theorem arms_at (s : F) {d : F} (hd : d ≠ 0) {M : Keys}
    (hm : M.card = 4) {a c : F} (h : Quartic M 0 a 0 c) :
    ∃ r : Twin, arcs s d M = arms s r.val.1 r.val.2 := by
  obtain ⟨x,y,hx,hy,hcover⟩ := two_radii hm h
  obtain ⟨i,hi⟩ := wings s hd hx
  obtain ⟨j,hj⟩ := wings s hd hy
  have e : arcs s d M ⊆ arms s i j := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    rw [arms,hi,hj]
    rcases hcover t ht with (rfl|rfl)|rfl|rfl <;> simp
  have he : i ≠ j := by
    intro hij
    subst j
    have a₀ := Finset.card_le_card e
    rw [arc_card s hd,hm,arms,Finset.union_self,four_wings_size] at a₀
    omega
  have eq := Finset.eq_of_subset_of_card_le e
    (by rw [arms_count s he,arc_card s hd,hm])
  rcases lt_or_gt_of_ne he with h₁|h₂
  · exact ⟨⟨(i,j),h₁⟩,eq⟩
  · refine ⟨⟨(j,i),h₂⟩,?_⟩
    change arcs s d M = arms s j i
    rw [eq]
    exact Finset.union_comm _ _

theorem brace_row (s : F) (i : Fin 5) (b : Bool) {M : Keys}
    (hm : M.card = 4) {a c : F} (h : Quartic M 0 a 0 c) :
    facing (arcs s (fourRay i) M) (shorter s (fourRay i)) b ∈ Finset.univ.image brace := by
  obtain ⟨r,hr⟩ := arms_at s (four_ray_ne i) hm h
  rw [hr]
  exact Finset.mem_image.mpr ⟨(s,b,r,i),Finset.mem_univ _,rfl⟩

end Return

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
