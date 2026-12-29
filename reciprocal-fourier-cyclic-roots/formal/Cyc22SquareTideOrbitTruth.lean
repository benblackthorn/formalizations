module

public import Cyc22SquareTideMinimum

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

theorem wind_ready {r : ℕ} {P : Tile} (p : Ready r P) (a : Dial) :
    Ready r (wind a P) := by
  obtain ⟨b,c,d⟩ := p
  simp only [Ready,wind,moved_card,b,c,center_move,d,dialAt,mul_zero,add_zero,and_self]

theorem scaled_test {q : ℂ} (hq : IsPrimitiveRoot q 22) {r s : ℕ}
    {P Q : Tile} (p : Ready r P) (v : Ready s Q) (i j : Dial) :
    fittedTest r (wind i P,wind j Q) ↔ fittedTest r (P,Q) := by
  change ((wind j Q).2ᶜ∩(wind j Q).1).card<r ∧
    testTen (bare (wind i P)) (bare (wind j Q))=true ↔
    (Q.2ᶜ∩Q.1).card<r ∧ testTen (bare P) (bare Q)=true
  rw [original_test hq (bare_size (wind_ready p i)) (bare_size (wind_ready v j)),
    original_test (twist_primitive hq (dialAt i) (dialAt j)) (bare_size p) (bare_size v)]
  have e := bed_rank hq false false (dialAt i) (dialAt j) P.2ᶜ P.1 Q.2ᶜ Q.1
  rw [move_compl,move_compl] at e
  simp only [bare,wind,←move_compl,←move_meet,moved_card]
  rw [e]

/-- The product of the two dilation orbits of T. -/
@[expose] def sheet (T : Duel) : Finset Duel := wheelSet T.1 ×ˢ wheelSet T.2

attribute [local irreducible] sheet

theorem sheet_closed {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {r s : ℕ} {T B : Duel} (h : T∈centered r s)
    (z : B∈sheet T) : B∈centered r s := by
  rcases B with ⟨P,Q⟩
  rw [sheet, Finset.mem_product, wheel_read, wheel_read] at z
  obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ := z
  have u := (@centered_read r s T).mp h
  refine (@centered_read r s (wind i T.1,wind j T.2)).mpr ?_
  exact ⟨wind_ready u.1 i,wind_ready u.2.1 j,(scaled_test hq u.1 u.2.1 i j).mpr u.2.2⟩

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
