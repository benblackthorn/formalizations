module

public import Cyc22SquareTideChartInverse

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Two layer bits and translations, together with the pair of tiles they act on. -/
abbrev FullTicket := Bool × Key × Bool × Key × Duel

/-- All allowed layer bits and translations for centered pairs at sizes r and s. -/
@[expose] def tickets (r s : ℕ) : Finset FullTicket :=
  Finset.univ ×ˢ (Finset.univ ×ˢ (highBits s ×ˢ (Finset.univ ×ˢ centered r s)))

/-- Recover both shores from their tiles, layer bits and translations. -/
@[expose] def original (x : FullTicket) : Cell :=
  (shoreAt x.1 (slide x.2.1) x.2.2.2.2.1,
    shoreAt x.2.2.1 (slide x.2.2.2.1) x.2.2.2.2.2)

theorem tickets_read {r s : ℕ} {l f : Bool} {a h : Key} {P Q : Tile} :
    (l,a,f,h,P,Q)∈tickets r s ↔
      (s=5 → f=false) ∧ Ready r P ∧ Ready s Q ∧ fittedTest r (P,Q) := by
  simp only [tickets,highBits,Finset.mem_product,Finset.mem_filter,
    Finset.mem_univ,true_and,centered_read]

theorem exact_image {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 0<r) (ord : r<s) (hi : s≤5) :
    slab q r s=(tickets r s).image original := by
  ext p
  rw [Finset.mem_image]
  constructor
  · intro k
    obtain ⟨l,f,X,Y,M,N,x,y,_,rfl⟩ := actual_preimage k
    obtain ⟨a,P,b,j⟩ := shift_source x lo
    obtain ⟨h,Q,c,i⟩ := shift_source y (lt_trans lo ord)
    have t := y.2.2.2
    rw [←j,←i] at k
    have ht := (translated_read hq ord hi b c l f t (slide a) (slide h)).mp k
    refine ⟨(l,a,f,h,P,Q),tickets_read.mpr ⟨t,b,c,ht⟩,?_⟩
    exact Prod.ext j i
  · rintro ⟨⟨l,a,f,h,P,Q⟩,m,rfl⟩
    obtain ⟨t,b,c,ht⟩ := tickets_read.mp m
    exact (translated_read hq ord hi b c l f t (slide a) (slide h)).mpr ht

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
