module

public import Cyc22SquareTideChartProduct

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

theorem original_injective {r s : ℕ} (lo : 0<r) (ord : r<s) (hi : s≤5) :
    Set.InjOn original (tickets r s) := by
  rintro ⟨l,a,f,h,P,Q⟩ m ⟨l',a',f',h',P',Q'⟩ n e
  obtain ⟨t,b,c,_⟩ := tickets_read.mp m
  obtain ⟨t',b',c',_⟩ := tickets_read.mp n
  have x : shoreAt l (slide a) P=shoreAt l' (slide a') P' := congrArg Prod.fst e
  have y : shoreAt f (slide h) Q=shoreAt f' (slide h') Q' := congrArg Prod.snd e
  have hr : r < 5 := lt_of_lt_of_le ord hi
  have g (i : Bool) : r=5 → i=false := fun k => False.elim (hr.ne k)
  obtain ⟨rfl,rfl,rfl⟩ := shift_ident lo hr.le b b' (g l) (g l') x
  obtain ⟨rfl,rfl,rfl⟩ := shift_ident (lt_trans lo ord) hi c c' t t' y
  rfl

theorem slab_centered {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 0<r) (ord : r<s) (hi : s≤5) :
    (slab q r s).card=(242*(highBits s).card)*(centered r s).card := by
  rw [exact_image hq lo ord hi,
    Finset.card_image_iff.mpr (original_injective lo ord hi)]
  simp only [tickets,Finset.card_product,
    show (Finset.univ : Finset Key).card=11 by decide,
    show (Finset.univ : Finset Bool).card=2 by decide]
  ring

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
