module

public import Cyc22RestReturn

/-! All and only the original repeated pairs outside the one-double bin. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem recognized_rows {p : Masks} {U V : Keys} {k c l a b : F}
    (lay : Layout p U V k c l a b) (m : Measured a b (copy c l U) (copy c l V)) :
    Recognized p := by
  obtain ⟨d,hd,hU,hV⟩ := m.centered_rows
  have hu := undo_row lay.scale hU
  have hv := undo_row lay.scale hV
  refine ⟨-c/l,d/l,k,l,div_ne_zero hd lay.scale,lay.scale,?_,?_,?_⟩
  · rcases lay.rows with ⟨he,ho⟩ | ⟨ho,he⟩
    · exact Or.inl ⟨he.trans hu,ho.trans hv⟩
    · exact Or.inr ⟨ho.trans hu,he.trans hv⟩
  · rw [lay.even,even_return m.repeated_pair]
  · exact lay.odd.trans (odd_return m.repeated_pair k l)

theorem balanced_coverage (q : C22ProjectiveRoot) : Coverage q := by
  intro p hp hb
  obtain ⟨U,V,k,c,l,a,b,lay,⟨m⟩⟩ := actual_measures hp hb
  exact recognized_rows lay m

theorem rest_count (q : C22ProjectiveRoot) :
    ((repeated q).filter fun p => ¬ doubles p.2 = 1).card = 24200 :=
  (literal_iff q).mpr (balanced_coverage q)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
