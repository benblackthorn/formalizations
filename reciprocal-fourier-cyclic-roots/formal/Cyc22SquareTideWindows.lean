module

public import Cyc22SquareTideNominees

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

/-- The two prefixes split tests, never labels or their multiplicities.
A high leading success is only permission to run the exact detector. -/
@[expose] def rectangle (r s : ℕ) (Y N : Finset Key) (A : Book) (d z : ℕ) : Prop :=
  ∀ D∈bunch (s+1),pack D 6=d → acceptedHigh r s (N,D)=true →
    Lead (N,D) → ∀ Z∈bunch (r+1),pack Z 3=z →
      catchTen ((Y,Z),(N,D))=true → Lead (Y,Z) → encodeWord ((Y,Z),(N,D))∈A

/-- Each of the 64 by 8 index windows satisfies the rectangle condition for A. -/
@[expose] def covers (r s : ℕ) (Y N : Finset Key) (A : Book) : Prop :=
  ∀ i : Fin 64,∀ j : Fin 8,rectangle r s Y N A i.val j.val

theorem by_windows {r s : ℕ} {Y N : Finset Key} {A : Book}
    (a : faithful r s A) (u : covers r s Y N A) :
    OpenAt r s Y N (A.image printWord) := by
  intro D d p l Z z v h
  let i : Fin 64 := ⟨pack D 6,pack_bound D 6⟩
  let j : Fin 8 := ⟨pack Z 3,pack_bound Z 3⟩
  exact decode_book a (u i j D d rfl p l Z z rfl h v)

theorem all_windows {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} (lo : 2≤r) (ord : r<s) (hi : s≤5) {A : Book}
    (a : faithful r s A)
    (u : ∀ Y∈letters r,∀ N∈letters s,covers r s Y N A) :
    measured r s=A.image printWord := by
  apply measured_exact hq lo ord hi
  · exact fun Y y N n => by_windows a (u Y y N n)
  · intro T k
    obtain ⟨w,t,rfl⟩ := Finset.mem_image.mp k
    exact (a _ t).2

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
