module

public import Cyc22SquareTideChartTravel

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport hiding Code

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem shift_ident {r : ℕ} {b d : Bool} {a h : Key} {P Q : Tile}
    (lo : 0<r) (hi : r≤5) (x : Ready r P) (y : Ready r Q)
    (t : r=5 → b=false) (u : r=5 → d=false)
    (e : shoreAt b (slide a) P=shoreAt d (slide h) Q) :
    b=d ∧ a=h ∧ P=Q := by
  obtain ⟨bit,m,n⟩ := slice_ident (ready_slice x hi t (slide a))
    (ready_slice y hi u (slide h)) e
  have c := congrArg center n
  rw [center_shift,center_shift,x.2.2,y.2.2,x.1,y.1,zero_add,zero_add] at c
  have f : a=h := mul_left_cancel₀ (cast_nonzero lo hi) c
  subst h
  have k := congrArg (fun A : Finset Key => Aᶜ) (travel_cancel _ m)
  exact ⟨bit,rfl,Prod.ext (travel_cancel _ n) (by simpa using k)⟩

theorem translated_read {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (ord : r<s) (top : s≤5) {P Q : Tile}
    (p : Ready r P) (v : Ready s Q) (l f : Bool) (t : s=5 → f=false)
    (g h : Code) :
    (shoreAt l g P,shoreAt f h Q)∈slab q r s ↔ fittedTest r (P,Q) := by
  have hr : r<5 := lt_of_lt_of_le ord top
  have a : r≤5 := hr.le
  have b : r=5 → l=false := fun k => False.elim (hr.ne k)
  rw [shoreAt,shoreAt,actual_read (ready_slice p a b g) (ready_slice v top t h) ord,
    ←move_meet,moved_card,bed_rank hq]
  change _ ↔ (Q.2ᶜ∩Q.1).card<r ∧ testTen (bare P) (bare Q)=true
  rw [original_test (twist_primitive hq g h) (bare_size p) (bare_size v)]; rfl

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
