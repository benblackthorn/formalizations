module

public import Order25FifthIntersectionStatement
public import Order25FifthIntersectionRestrict
import Order25FifthIntersectionDouble
import Order25FifthIntersectionRoute
import Order25FifthCensusSolution

public section

/- Reuse the no-input physical census, not a row-only substitution for
   the printed enlarged intersection. -/
namespace LegendrePairs.Order25.FifthCensus.Intersection

theorem accounting :
    Nat.card (Catalogue both enlargedCell) + Nat.card (Catalogue both enlargedCell) =
      Nat.card (Catalogue both ordinaryCell) + Nat.card Fixed := by
  rw [ordinary_size,enlarged_size]
  exact count_twice

theorem intersection_count : Nat.card (Catalogue both enlargedCell) = 3178 := by
  have e := accounting
  have old : Nat.card (Catalogue both ordinaryCell) = 5536 := Solution.answer.2.2.2.1
  rw [old,fixed_size] at e
  omega

/-- The printed counts and the converse symmetry test on eligible matrices. -/
theorem census_with_converse :
    Nat.card (Catalogue row ordinaryCell) = 284041 ∧
    Nat.card (Catalogue column ordinaryCell) = 284041 ∧
    Nat.card (Catalogue both ordinaryCell) = 5536 ∧
    Nat.card (Catalogue eligible ordinaryCell) = 562546 ∧
    Nat.card (Catalogue eligible enlargedCell) = 281683 ∧
    Nat.card (Catalogue both enlargedCell) = 3178 ∧
    Nat.card (Catalogue stationary ordinaryCell) = 820 ∧
    ∀ H : Square, eligible H →
      (ordinary (turn H) H ↔
        ∃ K : Square, eligible K ∧ ordinary H K ∧ ∀ i j, K i j = K j i) := by
  obtain ⟨_,r,c,b,u,f,w,symmetric⟩ := Solution.answer
  exact ⟨r,c,b,u,w,intersection_count,f,symmetric⟩

theorem answer : printedCensus := by
  obtain ⟨r,c,b,u,w,e,f,symmetric⟩ := census_with_converse
  refine ⟨r,c,b,u,w,e,f,?_⟩
  intro H h
  exact (symmetric H h.1).mp h.2

end LegendrePairs.Order25.FifthCensus.Intersection
