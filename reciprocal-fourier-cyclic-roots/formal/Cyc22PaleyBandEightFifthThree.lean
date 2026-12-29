module

public import Cyc22PaleyBandEightFifthLabels
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

/-- An ordering for polynomial manipulation only. It is never a counter
index, and neither the hole triple nor the minus triple is counted six times. -/
structure Three where
  /-- First of three distinct field sites. -/
  a : F
  /-- Second of three distinct field sites. -/
  b : F
  /-- Third of three distinct field sites. -/
  c : F
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

namespace Three

variable (t : Three)

/-- Underlying set of the three ordered sites. -/
@[expose] def sites : Keys := {t.a,t.b,t.c}
/-- First power sum of the three ordered sites. -/
@[expose] def total := t.a+t.b+t.c
/-- Second elementary symmetric sum of the three sites. -/
@[expose] def second := t.a*t.b+t.a*t.c+t.b*t.c
/-- Product of the three ordered field sites. -/
@[expose] def product := t.a*t.b*t.c

theorem card : t.sites.card = 3 :=
  Finset.card_eq_three.mpr ⟨_,_,_,t.ab,t.ac,t.bc,rfl⟩

theorem mem {x : F} : x ∈ t.sites ↔ x = t.a ∨ x = t.b ∨ x = t.c := by
  simp only [sites,Finset.mem_insert,Finset.mem_singleton]

theorem sum (f : F → F) : (∑ x ∈ t.sites, f x) = f t.a + f t.b + f t.c := by
  rw [sites,Finset.sum_insert (by simp [t.ab,t.ac] : t.a ∉ ({t.b,t.c} : Keys)),
    Finset.sum_insert (by simp [t.bc] : t.b ∉ ({t.c} : Keys)),Finset.sum_singleton,
    add_assoc]

theorem factor (x : F) :
    cubic t.total t.second t.product x = (x-t.a)*(x-t.b)*(x-t.c) := by
  unfold cubic total second product
  ring

theorem roots : Roots t.sites t.total t.second t.product := by
  intro x
  rw [factor,mem]
  simp only [mul_eq_zero,sub_eq_zero,or_assoc]

/-- Mean of the three sites using the inverse of three modulo eleven. -/
@[expose] def mean := 4*t.total

/-- Ordered triple obtained by subtracting its mean from each site. -/
@[expose] def center : Three := by
  have hi : Function.Injective (fun x : F => x-t.mean) := by
    intro a b he
    simpa only [sub_add_cancel] using congrArg (fun x => x+t.mean) he
  exact ⟨t.a-t.mean,t.b-t.mean,t.c-t.mean,hi.ne t.ab,hi.ne t.ac,hi.ne t.bc⟩

theorem centered : t.center.total = 0 := by
  simp only [center,mean,total]
  have char11 : (11 : F) = 0 := by decide
  linear_combination -(t.a+t.b+t.c)*char11

theorem transport : t.sites = move t.mean t.center.sites := by
  have he (x : F) : t.mean+(x-t.mean) = x := by ring
  simp only [sites,center,move,Finset.image_insert,Finset.image_singleton,he]

theorem order {S : Keys} (hs : S.card = 3) : ∃ t : Three, S = t.sites := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hs
  exact ⟨⟨a,b,c,hab,hac,hbc⟩,he⟩

end Three

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
