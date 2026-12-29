module

public import RFT41OrdinaryChains

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable {K L M : QComplex.{u}}

theorem hlin_comp (f : K ⟶ L) (g : L ⟶ M) (q : ℕ) (x : K.homology q) :
    hlin g q (hlin f q x) = hlin (f ≫ g) q x :=
  congrArg (fun a : K.homology q ⟶ M.homology q => a.hom x)
    (homologyMap_comp f g q).symm

theorem hlin_id (q : ℕ) (x : K.homology q) : hlin (𝟙 K) q x = x :=
  congrArg (fun a : K.homology q ⟶ K.homology q => a.hom x)
    (homologyMap_id K q)

theorem hlin_zero (L : QComplex.{u}) (q : ℕ) (x : K.homology q) :
    hlin (0 : K ⟶ L) q x = 0 :=
  congrArg (fun a : K.homology q ⟶ L.homology q => a.hom x)
    (homologyMap_zero K L q)

theorem hlin_sum (f g : K ⟶ L) (q : ℕ) (x : K.homology q) :
    hlin (f + g) q x = hlin f q x + hlin g q x :=
  congrArg (fun a : K.homology q ⟶ L.homology q => a.hom x)
    (homologyMap_add f g q)

theorem hlin_minus (f : K ⟶ L) (q : ℕ) (x : K.homology q) :
    hlin (-f) q x = -(hlin f q x) :=
  congrArg (fun a : K.homology q ⟶ L.homology q => a.hom x)
    (homologyMap_neg f q)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
