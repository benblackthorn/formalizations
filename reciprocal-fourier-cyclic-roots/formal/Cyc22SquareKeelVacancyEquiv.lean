module

public import Cyc22SquareKeelActiveKeys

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

/-- Existence of active data with simultaneous vanishing of the tune and charge sums. -/
@[expose] def folded (q : ℂ) (Z H Y N S : Finset Key) : Prop :=
  ∃ d v : Key → ℂ, Harbor.active H Y d v ∧
    (∀ t∈S,Harbor.tune (W q) Y v t=0) ∧
    ∀ z∈Z,(∑ t∈H,d t*W q (-z*t))+(∑ y∈Y,v y*burst (W q) N y z)=0

theorem fold_iff {q : ℂ} (hq : IsPrimitiveRoot q 22) (X Y M N : Finset Key) :
    Harbor.kernel (W q) X Y M N ↔ folded q Xᶜ (M∪N)ᶜ Y N (M∩N) := by
  constructor
  · rintro ⟨u,v,a,k⟩
    refine ⟨_,v,active_forward hq a k,?_,?_⟩
    · intro t ht
      obtain ⟨m,n⟩ := Finset.mem_inter.mp ht
      linear_combination (1/2)*k.1 t m - (1/2)*k.2 t n
    · intro z hz
      rw [←retro_assign hq,←recover_value k.1 k.2,retro_at hq,
        ite_eq_right (Finset.mem_compl.mp hz)]
  · rintro ⟨d,v,a,h,k⟩
    have law : ∀ z∈Xᶜ,
        retro q (assign (M∪N)ᶜ N d (Harbor.tune (W q) Y v)) z=0 :=
      fun z hz => (retro_assign hq _ _ _ _ _ _).trans (k z hz)
    have r := restore_on hq law
    refine ⟨_,v,active_backward hq a r,?_⟩
    unfold Harbor.signs
    rw [r]
    exact assign_signs d h

theorem rank_fold {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {Z : FiveSlots} {Y M N : Finset Key} (z : rising Z) (y : Y.card=3) :
    (block q (bed false Z.keysᶜ Y) (bed false M N)).rank<9 ↔
      folded q Z.keys (M∪N)ᶜ Y N (M∩N) := by
  have x : (Z.keysᶜ).card=6 := by
    have e := (five_keys z).1
    have k := eleven_keys Z.keys
    omega
  rw [short_bit hq x y,fold_iff hq,compl_compl]

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
