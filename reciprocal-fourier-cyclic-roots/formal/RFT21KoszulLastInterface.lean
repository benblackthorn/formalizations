module

public import RFT21KoszulMonicInterface
public import Mathlib.Data.Fintype.EquivFin

public section

/- The scalar equation is distinguished; the other equations may
   have any finite original address type. Reordering only the latter
   does not change the ideal or the actual quotient. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul
open scoped Classical

variable {R : Type} [CommRing R] {n : ℕ}

theorem prepend_rows (g : R) (f : Fin n → R) :
    generators (prepend g f) = enlarge (generators f) g := by
  have z : prepend g f 0 = g := rfl
  have s : tail (prepend g f) = f := funext fun _ => rfl
  apply le_antisymm
  · intro y hy
    obtain ⟨a,ha⟩ := (in_generators _ _).mp hy
    rw [dot_step,z,s] at ha
    refine ⟨a 0,(in_generators _ _).mpr ⟨tail a,?_⟩⟩
    rw [← ha]
    ring
  · intro y hy
    obtain ⟨t,ht⟩ := hy
    obtain ⟨b,hb⟩ := (in_generators _ _).mp ht
    refine (in_generators _ _).mpr ⟨prepend t b,?_⟩
    rw [dot_cons,z,s,hb]
    ring

variable {K σ ρ : Type} [Field K] [Fintype σ] [Fintype ρ]

theorem last_row (f : ρ → MvPolynomial σ K) (g : MvPolynomial σ K)
    (height : Fintype.card σ = Fintype.card ρ + 1)
    (finite : Module.Finite K
      (MvPolynomial σ K ⧸ enlarge (Ideal.span (Set.range f)) g)) :
    RegularAt (Ideal.span (Set.range f)) g := by
  let e : ρ ≃ Fin (Fintype.card ρ) := Fintype.equivFinOfCardEq rfl
  let b : Fin (Fintype.card ρ) → MvPolynomial σ K := f ∘ e.symm
  have eq : Set.range b = Set.range f := by
    apply Set.ext
    intro t
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨e.symm i,rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨e j,congrArg f (e.symm_apply_apply j)⟩
  have same : generators b = Ideal.span (Set.range f) := congrArg Ideal.span eq
  have small : Module.Finite K
      (MvPolynomial σ K ⧸ generators (prepend g b)) := by
    rw [prepend_rows,same]
    exact finite
  have h := finite_square (prepend g b) height small
  have s : tail (prepend g b) = b := funext fun _ => rfl
  rw [s,same] at h
  exact h

theorem last_map (f : ρ → MvPolynomial σ K) (g : MvPolynomial σ K)
    (height : Fintype.card σ = Fintype.card ρ + 1)
    (finite : Module.Finite K
      (MvPolynomial σ K ⧸ enlarge (Ideal.span (Set.range f)) g)) :
    Function.Injective (fun z : MvPolynomial σ K ⧸ Ideal.span (Set.range f) =>
      Ideal.Quotient.mk (Ideal.span (Set.range f)) g * z) :=
  injective_quotient (last_row f g height finite)

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
