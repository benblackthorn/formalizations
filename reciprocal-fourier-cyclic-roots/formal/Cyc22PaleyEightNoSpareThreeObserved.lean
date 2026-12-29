module

public import Cyc22PaleyEightNoSpareThreeRigidity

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

namespace ThreeCut

open FiveCut FourCut

/-- Fixed original ordered carriers, now with all three choices of
appended label compared using a common ordering of the triple. -/
structure Observed (X Y C D : Keys) (xQ yQ : Quartet) (m : CentralFold.TripleJets.Labels) : Prop
    extends Panels X Y C D where
  first : positions xQ = X
  second : positions yQ = Y
  shared : Sites m = D
  clean : Clean m
  passes : ∀ {v w}, v ∈ C \ D → w ∈ C \ D → Readings xQ yQ m v w

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {x y : Quartet}
    {m : CentralFold.TripleJets.Labels}

theorem Panels.observe (f : Panels X Y C D) (h : Holds q X Y C D) :
    ∃ x y m, Observed X Y C D x y m := by
  obtain ⟨x,hx,ix⟩ := quartet f.x
  obtain ⟨y,hy,iy⟩ := quartet f.y
  obtain ⟨m,hm,em⟩ := pack_three f.d
  obtain ⟨A,B,s⟩ := h
  have a : Indexed (slots x) X := by rw [← ix]; exact slots_cover x
  have b : Indexed (slots y) Y := by rw [← iy]; exact slots_cover y
  refine ⟨x,y,m,f,ix,iy,em,hm,?_⟩
  intro v w hv hw
  exact read_cross hx hy hm
    (by rw [em]; exact (Finset.mem_sdiff.mp hv).2)
    (by rw [em]; exact (Finset.mem_sdiff.mp hw).2) (f.cross s a b em hv hw)

theorem Observed.first_mass (f : Observed X Y C D x y m) : mass (slots x) = tot X := by
  have i : Indexed (slots x) X := by rw [← f.first]; exact slots_cover x
  exact i.mass_eq f.x

theorem Observed.second_mass (f : Observed X Y C D x y m) : mass (slots y) = tot Y := by
  have i : Indexed (slots y) Y := by rw [← f.second]; exact slots_cover y
  exact i.mass_eq f.y

/-- The second row mass and the common quadratic coefficient are
deduced from the original relation, not imposed in the chart. -/
theorem Observed.equal (f : Observed X Y C D x y m) (z : tot X = 0) :
    tot Y = 0 ∧ (datum (slots x)).q = (datum (slots y)).q := by
  obtain ⟨v,hv,w,hw,d⟩ := varying f.toPanels.extra m
  have a : mean (slots x) = 0 := by rw [Seven.Exterior.mean,f.first_mass,z,zero_div]
  have b := f.passes hv hw
  have r := means_agree b (fun h => d (by rw [h]))
  have k : mean (slots y) = 0 := r.symm.trans a
  refine ⟨?_,equal_squares (read_centered b a k) d⟩
  rw [Seven.Exterior.mean,f.second_mass] at k
  exact (div_eq_zero_iff.mp k).resolve_right (by decide)

theorem Observed.all_zero (f : Observed X Y C D x y m) (z : tot X = 0)
    (a : (datum (slots x)).u ≠ (datum (slots y)).u) (b : (datum (slots x)).q ≠ 0)
    {t : F} (ht : t ∈ C \ D) : (datum (border m t)).u = 0 := by
  obtain ⟨v,hv,w,hw,d⟩ := varying f.toPanels.extra m
  have i : mean (slots x) = 0 := by rw [Seven.Exterior.mean,f.first_mass,z,zero_div]
  have j : mean (slots y) = 0 := by rw [Seven.Exterior.mean,f.second_mass,(f.equal z).1,zero_div]
  exact (equal_cubes (read_centered (f.passes ht hv) i j) a).trans
    (zero_cubes (read_centered (f.passes hv hw) i j) d a b)

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
