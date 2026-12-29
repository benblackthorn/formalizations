module

public import Cyc22PaleyEightNoSpareFourFourthRead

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

namespace FourCut

open FiveCut

/-- Each actual mark separately constrains one and the same
ordered quartet of missing column keys. -/
structure EqAt (t : Quartet) (d : F) : Prop where
  pair : (FiveCut.profile t).q = 2*d^2
  fourth : 5*d^4-2*d*(FiveCut.profile t).u-(FiveCut.profile t).e = 0

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {t : Quartet} {d : F}

theorem Normal.at_mark (f : Normal X Y C D) (h : Holds q X Y C D)
    (ht : Separated t) (u : positions t = Cᶜ) (hd : d ∈ D) : EqAt t d := by
  have a := f.spine_mem h
  have e := f.marked h a ht u hd
  obtain ⟨z,l,b⟩ := f.low_moments h spine_clean a
  have ne := (f.no_flat h spine_clean a).2.2
  have w := (mul_eq_zero.mp (second_read e.low z l)).resolve_right ne
  have k : (FiveCut.profile t).q = 2*d^2 := by
    unfold curvature at w
    linear_combination (2*(FiveCut.profile t).q)*(by decide : (11:F) = 0) - w
  have r := (f.row_roots h spine_clean a).2.2.2.2
  have i := (recurrence_low r z l).fourth
  rw [b ne] at i
  have s : powerAt Y spine 4 = -powerAt Y spine 2 := by linear_combination i
  exact ⟨k,fourth_read e z ne s k⟩

theorem signs {i j : F} (a : EqAt t i) (b : EqAt t j) (w : i ≠ j) :
    i ≠ 0 ∧ j = -i ∧ (FiveCut.profile t).u = 0 ∧ (FiveCut.profile t).e = 5*i^4 := by
  have f : j = -i := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) (sub_ne_zero.mpr w))
    linear_combination b.pair - a.pair
  subst j
  have g : i ≠ 0 := fun z => w (by rw [z,neg_zero])
  have r : (FiveCut.profile t).u = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (4:F) ≠ 0) g)
    linear_combination b.fourth - a.fourth
  refine ⟨g,rfl,r,?_⟩
  linear_combination -a.fourth - 2*i*r

theorem Normal.both_marks (f : Normal X Y C D) (h : Holds q X Y C D)
    (ht : Separated t) (u : positions t = Cᶜ) :
    ∃ d : F, d ≠ 0 ∧ D = {d,-d} ∧ (FiveCut.profile t).q = 2*d^2 ∧
        (FiveCut.profile t).u = 0 ∧ (FiveCut.profile t).e = 5*d^4 := by
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp f.d
  have a := f.at_mark h ht u (show i ∈ D by rw [e]; simp)
  have b := f.at_mark h ht u (show j ∈ D by rw [e]; simp)
  obtain ⟨n,r,s,v⟩ := signs a b ne
  exact ⟨i,n,by rw [e,r],a.pair,s,v⟩

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
