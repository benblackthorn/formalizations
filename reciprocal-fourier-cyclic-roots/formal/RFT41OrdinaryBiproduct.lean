module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import RFT41OrdinaryFunctor

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

universe u

variable (K L : QComplex.{u})

/-- Projections, with inverse the sum of the two inclusions. -/
@[expose] noncomputable def splitQ (q : ℕ) :
    (K ⊞ L).homology q ≃ₗ[ℚ] (K.homology q × L.homology q) where
  toFun x := (hlin (biprod.fst : K ⊞ L ⟶ K) q x, hlin (biprod.snd : K ⊞ L ⟶ L) q x)
  invFun y := hlin (biprod.inl : K ⟶ K ⊞ L) q y.1 + hlin (biprod.inr : L ⟶ K ⊞ L) q y.2
  map_add' x y := Prod.ext
    (map_add (hlin (biprod.fst : K ⊞ L ⟶ K) q) x y)
    (map_add (hlin (biprod.snd : K ⊞ L ⟶ L) q) x y)
  map_smul' a x := Prod.ext
    (map_smul (hlin (biprod.fst : K ⊞ L ⟶ K) q) a x)
    (map_smul (hlin (biprod.snd : K ⊞ L ⟶ L) q) a x)
  left_inv x := by
    change hlin (biprod.inl : K ⟶ K ⊞ L) q (hlin (biprod.fst : K ⊞ L ⟶ K) q x) +
      hlin (biprod.inr : L ⟶ K ⊞ L) q (hlin (biprod.snd : K ⊞ L ⟶ L) q x) = x
    rw [hlin_comp, hlin_comp, ← hlin_sum, biprod.total, hlin_id]
  right_inv y := by
    rcases y with ⟨x, z⟩
    apply Prod.ext
    · change hlin (biprod.fst : K ⊞ L ⟶ K) q
        (hlin (biprod.inl : K ⟶ K ⊞ L) q x + hlin (biprod.inr : L ⟶ K ⊞ L) q z) = x
      rw [map_add, hlin_comp, hlin_comp, biprod.inl_fst, biprod.inr_fst,
        hlin_id, hlin_zero, add_zero]
    · change hlin (biprod.snd : K ⊞ L ⟶ L) q
        (hlin (biprod.inl : K ⟶ K ⊞ L) q x + hlin (biprod.inr : L ⟶ K ⊞ L) q z) = z
      rw [map_add, hlin_comp, hlin_comp, biprod.inl_snd, biprod.inr_snd,
        hlin_zero, hlin_id, zero_add]

theorem splitQ_apply (q : ℕ) (x : (K ⊞ L).homology q) :
    splitQ K L q x =
      (hlin (biprod.fst : K ⊞ L ⟶ K) q x, hlin (biprod.snd : K ⊞ L ⟶ L) q x) := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
