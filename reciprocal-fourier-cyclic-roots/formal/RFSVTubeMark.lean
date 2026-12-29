module

public import RFSVTubeCoordinates

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Koszul

variable {ι : Type*} (F H : ι → MvPolynomial ι ℂ) (p : ι → ℂ)
  (hp : ∀ i, MvPolynomial.eval p (F i) = 0)

/-- Character given by evaluation at the marked point over zero. -/
@[expose] noncomputable def markedCharacter : (MvPolynomial ι ℂ[X] ⧸ equations F H) →ₐ[ℂ] ℂ :=
  let ψ : MvPolynomial ι ℂ[X] →ₐ[ℂ] ℂ :=
    { atParameter p 0 with
      commutes' := by
        intro c
        change atParameter p 0 (MvPolynomial.C (C c)) = c
        simp [atParameter] }
  Ideal.Quotient.liftₐ _ ψ (fun _ h => RingHom.mem_ker.mp (at_special_ker F H p hp h))

theorem marked_mk (r : MvPolynomial ι ℂ[X]) :
    markedCharacter F H p hp (Ideal.Quotient.mk (equations F H) r) = atParameter p 0 r :=
  rfl

theorem marked_kernel :
    RingHom.ker (markedCharacter F H p hp).toRingHom = (specialPoint F H p hp).asIdeal := by
  apply Ideal.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, marked_mk, special_mem]

theorem marked_parameter : markedCharacter F H p hp (param (equations F H)) = 0 := by
  rw [param, marked_mk]
  simp [atParameter]

theorem marked_coordinates :
    (fun i => markedCharacter F H p hp (coord (equations F H) i)) = p := by
  funext i
  rw [coord, marked_mk]
  simp [atParameter]

theorem marked_unique (O : Set (ι → ℂ))
    (hi : ∀ q ∈ O, (∀ i, MvPolynomial.eval q (F i) = 0) → q = p)
    (χ : (MvPolynomial ι ℂ[X] ⧸ equations F H) →ₐ[ℂ] ℂ)
    (ht : χ (param (equations F H)) = 0) (ho : (fun i => χ (coord (equations F H) i)) ∈ O) :
    χ = markedCharacter F H p hp := by
  have he : (fun i => χ (coord (equations F H) i)) = p := by
    apply hi _ ho
    intro i
    simpa [ht] using read_equations F H χ i
  apply AlgHom.ext
  intro a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [read_coordinates, marked_mk, ht, he]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
