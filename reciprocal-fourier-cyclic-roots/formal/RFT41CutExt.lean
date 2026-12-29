module

import RFT41LogPresentation
public import RFT41CutPack

public section

open CyclicLocalizationFragment.LogChart renaming inv_unique → same_inverse

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

theorem cut_ext {f : MvPolynomial P.J ℂ} (p q : Point (replaceRow P d f) A)
    (hz : location P p.val = location P q.val) (hy : P.invs p.val d = P.invs q.val d) :
    p = q := by
  apply Subtype.ext
  funext i
  rcases i with k | i
  · have h := DFunLike.congr_fun hz (P.u k)
    rw [location, location, P.at_coord, P.at_coord] at h
    exact h
  · by_cases hi : i = d
    · subst i
      exact hy
    · have h := mark_old P d p ⟨i, hi⟩
      rw [hz] at h
      exact same_inverse h (mark_old P d q ⟨i, hi⟩)

theorem location_change {f : MvPolynomial P.J ℂ} (p : Point (replaceRow P d f) A)
    {B : Type*} [CommRing B] [Algebra ℂ B] (g : A →ₐ[ℂ] B) (r : Dual ℂ E) :
    location P (baseChange _ g p).val r = g (location P p.val r) := by
  rw [location, location, P.at_map]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
