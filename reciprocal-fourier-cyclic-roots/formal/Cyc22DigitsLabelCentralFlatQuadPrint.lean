module

public import Cyc22DigitsLabelCentralFlatQuadNormalize
import Mathlib.Data.Finset.Prod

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

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

/-- Row orientation paired with a physical column code. -/
abbrev Facing := Bool × ColumnCode
/-- Card, affine cut and orientation for a quartet grid. -/
abbrev Form (i : Fin 4) := Fin (nCard i) × (F × F) × Facing

/-- All origins paired with the slopes of the representative shape. -/
abbrev cuts (i : Fin 4) : Finset (F × F) := Finset.univ ×ˢ slopes (shapeIndex i)
/-- Choices of a card, an allowed cut and an orientation. -/
abbrev forms (i : Fin 4) : Finset (Form i) :=
  Finset.univ ×ˢ ((cuts i) ×ˢ Finset.univ)

/-- Grid image of a specified quartet form. -/
abbrev stamp (i : Fin 4) (p : Form i) : Masks :=
  impression p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 p.2.1.1 p.2.1.2 i p.1

/-- Set of grid images of all forms for one representative. -/
abbrev prints (i : Fin 4) : Finset Masks := (forms i).image (stamp i)
/-- Union of quartet grid images from all representatives. -/
def certified : Finset Masks := Finset.univ.biUnion prints

attribute [local irreducible] certified

theorem certified_eq : certified = Finset.univ.biUnion prints := by rw [certified]

theorem form_mem {i : Fin 4} {p : Form i} :
    p ∈ forms i ↔ p.2.1.2 ∈ slopes (shapeIndex i) := by
  simp only [forms,cuts,Finset.mem_product,Finset.mem_univ,true_and,and_true]

theorem certified_iff {p : Masks} :
    p ∈ certified ↔ ∃ (i : Fin 4) (r a : F) (k : Fin (nCard i)) (b c : Bool) (h : F)
      (d : Bool), a ∈ slopes (shapeIndex i) ∧ impression b c h d r a i k = p := by
  rw [certified,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,hm⟩
    obtain ⟨⟨k,⟨r,a⟩,b,c,h,d⟩,hp,he⟩ := Finset.mem_image.mp hm
    exact ⟨i,r,a,k,b,c,h,d,form_mem.mp hp,he⟩
  rintro ⟨i,r,a,k,b,c,h,d,ha,he⟩
  exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
    ⟨(k,(r,a),b,c,h,d),form_mem.mpr ha,he⟩⟩

theorem certified_hit (b c : Bool) (h : F) (hy : Separated y) (ht : Separated t)
    (hc : CentreZero q d y t) : grid b c h d y t ∈ certified := by
  apply certified_iff.mpr
  obtain ⟨i,r,a,k,ha,he,hk⟩ := concrete_cover hy ht hc
  exact ⟨i,r,a,k,b,c,h,d,ha,by rw [impression,grid,grid,he,hk]⟩

theorem covered {p : Masks} (hp : p ∈ sectorMasks q 5) :
    p ∈ certified ∨ other p ∈ certified := by
  obtain ⟨U,V⟩ := p
  obtain ⟨b,c,h,d,y,t,hy,ht,rfl,rfl,_⟩ := five_actual.mp hp
  rcases (actual_split q b c h d hy ht).mp hp with he|he
  · apply Or.inl
    change grid b c h d y t ∈ certified
    exact certified_hit b c h hy ht he
  refine .inr ?_
  change other (grid b c h d y t) ∈ certified
  rw [paired_grid]
  exact certified_hit (!b) (!c) h ht hy he

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
