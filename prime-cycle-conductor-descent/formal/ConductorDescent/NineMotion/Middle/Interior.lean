module

public import ConductorDescent.NineMotion.AtThree
import ConductorDescent.NineMotion.Middle.Coverage
import ConductorDescent.NineMotion.Middle.NoRows

/-!
# Excluding the interior comparison

The two small supports would give an integral profile
in the catalogue. After choosing an affine representative,
the two finite-ring tests give a contradiction.
-/

public section

namespace ConductorDescent.NineMotion.Middle

theorem no_interior : ¬ InteriorComparison := by
  rintro ⟨S,T,U,V,p,q,h,g,hl,hx⟩
  obtain ⟨v,hc,hv⟩ := obtain_profile h g hl hx
  obtain ⟨i,r,d,B,C,D,hm⟩ := Pairs.normalize h g hl (Catalogue.exhaustive hc) hv
  exact Square.none.reject hm.seed_lt hm

end ConductorDescent.NineMotion.Middle
