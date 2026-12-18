module

public import ConductorDescent.Further.AtFortyFour.Projection.Contradiction
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic0
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic1
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic2
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic3
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic4
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic5
import ConductorDescent.Further.AtFortyFour.Cases.Cyclic6
import ConductorDescent.Further.AtFortyFour.Cases.Klein0
import ConductorDescent.Further.AtFortyFour.Cases.Klein1
import ConductorDescent.Further.AtFortyFour.Cases.Klein2

/-!
# Combining the ten lifting calculations

There is no terminal digit. Every projected solution belongs to
the constant or paired case of the final argument.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

private abbrev Conclusion (k : Bool) (p : Case) :=
  ∀ (last : Bool) (h : Board), Rules k last (marks p) h → last = false ∧ Lifted k p h

private theorem plain {k : Bool} {p : Case} (single : twins k p = false)
    (stop : ∀ {h}, Rules k true (marks p) h → False)
    (uniform : ∀ {h}, Rules k false (marks p) h → Uniform (marks p) h) :
    Conclusion k p := by
  intro last h eq
  cases last
  · exact ⟨rfl, by simpa [Lifted, single] using uniform eq⟩
  exact (stop eq).elim

private theorem double {k : Bool} {p : Case} (together : twins k p = true)
    (stop : ∀ {h}, Rules k true (marks p) h → False)
    (paired : ∀ {h}, Rules k false (marks p) h → Paired k p h) :
    Conclusion k p := by
  intro last h eq
  cases last
  · exact ⟨rfl, by simpa [Lifted, together] using paired eq⟩
  exact (stop eq).elim

private theorem solve (k : Bool) (p : Case) (use : Used k p) : Conclusion k p := by
  cases k <;> fin_cases p
  · exact double rfl Klein0.stop Klein0.paired
  · exact double rfl Klein1.stop Klein1.paired
  · exact plain rfl Klein2.stop Klein2.uniform
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact absurd use (by decide)
  · exact plain rfl Cyclic0.stop Cyclic0.uniform
  · exact plain rfl Cyclic1.stop Cyclic1.uniform
  · exact plain rfl Cyclic2.stop Cyclic2.uniform
  · exact plain rfl Cyclic3.stop Cyclic3.uniform
  · exact plain rfl Cyclic4.stop Cyclic4.uniform
  · exact double rfl Cyclic5.stop Cyclic5.paired
  · exact double rfl Cyclic6.stop Cyclic6.paired

theorem impossible {G : Type*} [Fintype G] [CommGroup G] {n : ℕ}
    (H : Higher 3 n G) : False := by
  obtain ⟨L,k,f,p,use,h⟩ := ten_layouts H
  have fst : first L f = marks p := by funext x; exact h _ _
  have eq := rules L f
  rw [fst] at eq
  obtain ⟨last,lifted⟩ := solve k p use _ _ eq
  have pos : n ≠ 0 := of_decide_eq_false last
  exact no_projection (pow_dvd_pow 3 (by omega : 2 ≤ n+1)) use fst lifted

end Lift

end ConductorDescent.FortyFour
