module

public import Cyc22SquareKeelExact

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem share {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {X M N : Finset Key} {h w : Key}
    (x : X.card=7) (s : M.card+N.card=9)
    (one : M∩N={h}) (free : w∈(M∪N)ᶜ) (a b : Key) :
    (∃ α β d,(α≠0 ∨ β≠0) ∧ panelTest q Xᶜ M N a b α β d) ↔
      admits q Xᶜ (((M∪N)ᶜ).erase w) (singleSpike q N a b h) (another q w) := by
  constructor
  · rintro ⟨α,β,d,nz,k⟩
    have r := vanish_shared (X:=X) hq one k
    have n : α≠0 := by
      intro u
      have t : β=0 := by rw [r,u,zero_mul,neg_zero]
      exact (nz.resolve_left (not_not.mpr u)) t
    rw [r] at k
    exact ⟨α,d w,d,.inl n,(common_read (X:=X) hq one free _ _ _ _).mp k⟩
  · rintro ⟨α,γ,d,nz,k⟩
    have e : sharedTest q X M N a b h w α γ d := k
    have k' := recover_panel hq one free e
    refine ⟨_,_,_,.inl ?_,k'⟩
    intro z
    subst α
    rw [zero_mul,neg_zero] at k'
    have d0 := Finset.card_union_add_card_inter M N
    rw [one,Finset.card_singleton] at d0
    have eq := no_ghost hq x (by omega) k' w free
    exact (nz.resolve_left (by simp)) (by simpa [putAt] using eq)

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
