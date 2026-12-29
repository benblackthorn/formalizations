module

public import RFT41ProductRows

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Deletion Compactness Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) (d : I)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Scale the distinguished inverse variable while retaining all other coordinates. -/
noncomputable abbrev rescale (ε : ℂ) (v : P.J → S) : P.J → S :=
  Sum.elim (P.x v) (fun i => if i = d then ε • P.invs v i else P.invs v i)

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem scale_x (ε : ℂ) (v : P.J → S) : P.x (rescale P d ε v) = P.x v := rfl

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem scale_y (ε : ℂ) (v : P.J → S) : P.invs (rescale P d ε v) d = ε • P.invs v d :=
  ite_eq_left rfl

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem scale_old {i : I} (hi : i ≠ d) (ε : ℂ) (v : P.J → S) :
    P.invs (rescale P d ε v) i = P.invs v i := ite_eq_right hi

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem rescale_twice {a b : ℂ} (h : a * b = 1) (v : P.J → S) :
    rescale P d a (rescale P d b v) = v := by
  funext q
  rcases q with k | i
  · rfl
  · change P.invs (rescale P d a (rescale P d b v)) i = P.invs v i
    by_cases hi : i = d
    · rw [hi, scale_y, scale_y, smul_smul, h, one_smul]
    · rw [scale_old P d hi, scale_old P d hi]

omit [Fintype I] [FiniteDimensional ℂ E] in
theorem rescale_natural {A : Type*} [CommRing A] [Algebra ℂ A]
    (f : S →ₐ[ℂ] A) (ε : ℂ) (v : P.J → S) :
    f ∘ rescale P d ε v = rescale P d ε (f ∘ v) := by
  funext q
  rcases q with k | i
  · rfl
  · change f (P.invs (rescale P d ε v) i) = P.invs (rescale P d ε (f ∘ v)) i
    by_cases hi : i = d
    · rw [hi, scale_y, scale_y, map_smul]; rfl
    · rw [scale_old P d hi, scale_old P d hi]; rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
