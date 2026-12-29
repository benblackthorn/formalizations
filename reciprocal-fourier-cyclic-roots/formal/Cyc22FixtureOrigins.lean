module

public import Cyc22FixturePhysicalStats
public import Cyc22FixtureShoreSection

public section

/- Static tests on five original shores, never on affine copies.
Each Probe decision uses one slope and at most nine source and nine
target keys. B and C have literally identical columns. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover

/-- Rigidity, larger parity size and overlap count of a prototype. -/
structure Origin (X : Nine) (s : Bool) (m d : ℕ) : Prop where
  rigid : Rigid X s
  long : longSize (base X) = m
  repeated : overlaps (base X) = d

private theorem stamp {X : Nine} {s : Bool} {m d : ℕ} (t : G)
    (inj : ∀ i j, X i=X j → i=j)
    (sm : (∑ i, X i) = t) (tests : ∀ i, Probe X s t i)
    (neg : s=true → ∀ i, ∃ j, X j= -X i)
    (bits : longSize (base X)=m)
    (keys : overlaps (base X)=d) : Origin X s m d := by
  refine ⟨⟨fun {i j} => inj i j,?_,neg⟩,bits,keys⟩
  rw [sm]
  exact tests

theorem rowA : Origin U false 8 1 := by
  refine stamp (X := U) (s := false) (m := 8) (d := 1) 13
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  refine cover10 (Probe U false 13) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    unfold Probe <;> decide

theorem rowB : Origin OuterAP.X false 8 1 := by
  refine stamp (X := OuterAP.X) (s := false) (m := 8) (d := 1) 21
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  refine cover10 (Probe OuterAP.X false 21) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    unfold Probe <;> decide

theorem rowC : Origin Skew.X false 8 1 := by
  refine stamp (X := Skew.X) (s := false) (m := 8) (d := 1) 21
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  refine cover10 (Probe Skew.X false 21) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    unfold Probe <;> decide

theorem colA : Origin V true 5 0 := by
  refine stamp (X := V) (s := true) (m := 5) (d := 0) 0
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  refine cover10 (Probe V true 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    unfold Probe <;> decide

theorem colB : Origin OuterAP.Y false 5 0 := by
  refine stamp (X := OuterAP.Y) (s := false) (m := 5) (d := 0) 0
    (by decide) (by decide) ?_ (by decide) (by decide) (by decide)
  refine cover10 (Probe OuterAP.Y false 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    unfold Probe <;> decide

theorem colC : Origin Skew.Y false 5 0 := colB

end Cyc22.Eleven.Fixture.Transport.Cover
end
