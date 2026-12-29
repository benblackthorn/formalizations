module

public import RFT21UniversalRowsInterface

public section

/- An algebra map between the complex algebras must also specify
   the parameter action. The two coordinate lists alone do not do so. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Universal
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable {V : Submodule ℂ (ι → ℂ)} {o : ι} {u : ι → A}
variable {R : Type*} [CommRing R] [Algebra ℂ R]

omit [DecidableEq ι] in
theorem linear_map {B : Type*} [CommRing B] [Algebra ℂ B]
    {l r : ι → R} (h : LinearRows V l r) (f : R →ₐ[ℂ] B) :
    LinearRows V (f ∘ l) (f ∘ r) := by
  constructor
  · intro c hc
    simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using
      congrArg f (h.left c hc)
  · intro v
    simpa only [map_sum,map_smul,map_zero,Function.comp_apply] using
      congrArg f (h.right v)

omit [DecidableEq ι] in
theorem same (f g : Coords V o u →ₐ[ℂ] R)
    (ha : ∀ t : A, f (algebraMap A (Coords V o u) t) = g (algebraMap A (Coords V o u) t))
    (hx : ∀ i, f (x V o u i) = g (x V o u i))
    (hd : ∀ i, f (d V o u i) = g (d V o u i)) : f = g := by
  apply AlgHom.ext
  intro t
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=A) (relations V o u) t
  change f (pi V o u p) = g (pi V o u p)
  induction p using MvPolynomial.induction_on with
  | C b =>
    have hb : pi V o u (MvPolynomial.C b) = algebraMap A (Coords V o u) b :=
      (pi V o u).commutes b
    rw [hb]
    exact ha b
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    have hi : f (pi V o u (MvPolynomial.X i)) = g (pi V o u (MvPolynomial.X i)) := by
      cases i with
      | inl j => exact hx j
      | inr j => exact hd j
    simp only [map_mul,hp,hi]

end Deletion.Universal
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
