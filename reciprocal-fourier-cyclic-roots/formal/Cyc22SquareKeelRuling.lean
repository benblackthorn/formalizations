module

public import Cyc22SquareKeelNoPairGhost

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

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Equivalence of admissible charge functions with active three-term combinations. -/
@[expose] def ruling (q : ℂ) (E Y N S : Finset Key) (F G H : Key → ℂ) : Prop :=
  ∀ C : Key → ℂ,
    (∃ d v,Harbor.active E Y d v ∧ (∀ t∈S,Harbor.tune (W q) Y v t=0) ∧
      charge q E Y N d v=C) ↔
    (∃ x y z,active x y z ∧ line3 F G H x y z=C)

theorem by_ruling {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {E Y N S : Finset Key} {i j : Key} {Z : FiveSlots} {F G H : Key → ℂ}
    (ij : i≠j) (fi : i∉E) (fj : j∉E) (ab : Z.i≠Z.j)
    (r : ruling q E Y N S F G H) :
    folded q Z.keys (insert i (insert j E)) Y N S ↔
      signed5 (another q i) (another q j) F G H Z=0 := by
  rw [← strikes_iff _ _ _ _ _ _ (wave_pivot hq ij ab)]
  constructor
  · rintro ⟨d,v,n,k,h⟩
    have a := charge_active hq (N:=N) ij fi fj ab n h
    obtain ⟨x,y,z,b,e⟩ := (r _).mp ⟨d,v,a,k,rfl⟩
    refine ⟨d i,d j,x,y,z,b,?_⟩
    intro t ht
    rw [e,←free_charge q ij fi fj]
    exact h t ht
  · rintro ⟨u,w,x,y,z,b,h⟩
    obtain ⟨d,v,n,k,e⟩ := (r _).mpr ⟨x,y,z,b,rfl⟩
    refine ⟨loadTwo i j u w d,v,?_,k,?_⟩
    · rcases n with ⟨t,ht,nz⟩|nv
      · left
        exact ⟨t,by simp [ht],by rw [within_pair fi fj u w d ht]; exact nz⟩
      · exact Or.inr nv
    · intro t ht
      change charge q (insert i (insert j E)) Y N (loadTwo i j u w d) v t=0
      rw [insert_charge q ij fi fj,e]
      exact h t ht

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
