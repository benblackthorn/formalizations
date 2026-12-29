module

public import RFT41OrdinaryBiproduct
public import RFT41OrdinaryPushout

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

theorem split_common (q : ℕ) (x : groupQ (s ∩ t : Set A) q) :
    splitQ (chains s) (chains t) q (hlin (fromCommon s t) q x) = wedgeQ s t q x := by
  have aux {K L M : QComplex.{u}} (f : K ⟶ L) (g : K ⟶ M) (y : K.homology q) :
      splitQ L M q (hlin (biprod.lift f (-g)) q y) =
        (hlin f q y, -(hlin g q y)) := by
    rw [splitQ_apply, hlin_comp, hlin_comp, biprod.lift_fst, biprod.lift_snd, hlin_minus]
  exact aux (incC Set.inter_subset_left) (incC Set.inter_subset_right) x

theorem split_merge (q : ℕ) (x : (chains s ⊞ chains t).homology q) :
    hlin (intoUnion s t) q x =
      mergeQ s t q (splitQ (chains s) (chains t) q x) := by
  rw [intoUnion, biprod.desc_eq, hlin_sum, splitQ_apply,
    ← hlin_comp, ← hlin_comp]; rfl

theorem comparison_merge (q : ℕ) (x : (chains s ⊞ chains t).homology q) :
    hlin (comparison s t) q (hlin (cokernel.π (fromCommon s t)) q x) =
      mergeQ s t q (splitQ (chains s) (chains t) q x) := by
  rw [hlin_comp, comparison_fac, split_merge]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
