module

public import Cyc22PaleyEightNoSpareFourRadius

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.GroupWithZero.Units.Fintype

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming canonicalSkewStep_nonzero → ray_ne

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  renaming canonicalSkewStep → cutRay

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

/-- Row origin, nonzero row scale and column origin. -/
abbrev Coord := F × Fˣ × F
/-- Coordinate data paired with one of five direction indices. -/
abbrev Tag := Coord × Fin 5
/-- Direction tag with an orientation bit. -/
abbrev Code := Tag × Bool

/-- Affine chart with nonvanishing scale certified by the unit. -/
abbrev coord (p : Coord) : Chart := ⟨p.1,p.2.1.val,p.2.1.ne_zero,p.2.2⟩

theorem unpack (k : Chart) : ∃ p : Coord, coord p = k := by
  cases k with
  | mk m a h u => exact ⟨(m,Units.mk0 a h,u),rfl⟩

/-- Left row residues transported by the chosen chart. -/
abbrev rowX (p : Tag) := sendKeys (coord p.1).row leftSet
/-- Right row residues transported by the chosen chart. -/
abbrev rowY (p : Tag) := sendKeys (coord p.1).row rightSet
/-- Transport of the complement of the three holes to the long column block. -/
abbrev wide (p : Tag) := sendKeys (coord p.1).col (holes (cutRay p.2))ᶜ
/-- Transport of the marked pair to the short column block. -/
abbrev thin (p : Tag) := sendKeys (coord p.1).col (marks (cutRay p.2))

theorem send_card (e : F ≃ F) (T : Keys) : (sendKeys e T).card = T.card :=
  Finset.card_image_of_injective _ e.injective

theorem tagged_frame (p : Tag) : Frame (rowX p) (rowY p) (wide p) (thin p) := by
  have e := literal_normal (ray_ne p.2)
  refine ⟨(send_card (coord p.1).row leftSet).trans e.x,
    (send_card (coord p.1).row rightSet).trans e.y,?_,
    (send_card (coord p.1).col (holes (cutRay p.2))ᶜ).trans e.c,
    (send_card (coord p.1).col (marks (cutRay p.2))).trans e.d⟩
  refine Finset.disjoint_left.mpr ?_
  intro x l r
  exact Finset.disjoint_left.mp apart
    ((send_mem (coord p.1).row leftSet x).mp l)
    ((send_mem (coord p.1).row rightSet x).mp r)

theorem tagged_holds (q : C22ProjectiveRoot) (p : Tag) :
    Holds q (rowX p) (rowY p) (wide p) (thin p) :=
  (pull_classification (tagged_frame p)).mpr
    ⟨coord p.1,cutRay p.2,ray_ne p.2,rfl,rfl,rfl,rfl⟩

theorem exists_tag {q : C22ProjectiveRoot} {X Y C D : Keys}
    (f : Frame X Y C D) (h : Holds q X Y C D) :
    ∃ p, X = rowX p ∧ Y = rowY p ∧ C = wide p ∧ D = thin p := by
  obtain ⟨k,t,n,x,y,a,b⟩ := (pull_classification f).mp h
  obtain ⟨i,v,w⟩ := ray_cover n
  obtain ⟨p,rfl⟩ := unpack k
  rw [v] at a
  rw [w] at b
  exact ⟨(p,i),x,y,a,b⟩

/-- True means the larger layer is the physical even column layer. -/
abbrev label (p : Code) : Masks :=
  (pack (rowX p.1) (rowY p.1),
    if p.2 then pack (wide p.1) (thin p.1) else pack (thin p.1) (wide p.1))

theorem code_card : Fintype.card Code = 12100 := by
  simp only [Code,Tag,Coord,Fintype.card_prod,Fintype.card_units,
    ZMod.card,Fintype.card_fin,show Fintype.card Bool = 2 by decide]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
