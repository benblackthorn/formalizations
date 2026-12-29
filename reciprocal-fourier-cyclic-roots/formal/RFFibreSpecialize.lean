module

public import RFFibrePoints

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)
  {S : Type*} [CommRing S] [Algebra ℂ S]

theorem vanish (p : Point F S) : relations F ≤ RingHom.ker (aeval (R := ℂ) p.val).toRingHom := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact RingHom.mem_ker.mpr (p.property i)

/-- Evaluation of the coordinate algebra at an algebra-valued point. -/
@[expose] noncomputable def liftPoint (p : Point F S) : CoordRing F →ₐ[ℂ] S :=
  Ideal.Quotient.liftₐ _ (aeval p.val) fun _ h => RingHom.mem_ker.mp (vanish F p h)

theorem liftPoint_cls (p : Point F S) (g : MvPolynomial ι ℂ) :
    liftPoint F p (cls F g) = aeval p.val g := rfl

theorem liftPoint_generic (p : Point F S) :
    baseChange F (liftPoint F p) (generic F) = p := by
  apply Subtype.ext
  funext i
  change liftPoint F p (cls F (X i)) = p.val i
  rw [liftPoint_cls, aeval_X]

theorem ring_ext {f g : CoordRing F →ₐ[ℂ] S}
    (h : baseChange F f (generic F) = baseChange F g (generic F)) : f = g := by
  apply Ideal.Quotient.algHom_ext ℂ
  have he : (f.comp (cls F)) ∘ X = (g.comp (cls F)) ∘ X := by
    funext j
    exact congrArg (fun p : Point F S => p.val j) h
  exact (aeval_unique _).trans ((congrArg (aeval (R := ℂ)) he).trans (aeval_unique _).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
