module

public import RFT21ModuleNakayamaInterface

public section

/- Clear a finite family simultaneously in the actual one-inverse
   parameter ring. This never embeds the family algebra in a field. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Comparison
open scoped BigOperators Classical
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B]
variable [Algebra ℂ A] [Algebra ℂ B] [Algebra A B] [IsScalarTower ℂ A B]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Powers of one polynomial in the parameter clear all denominators. -/
@[expose] def Clears (s d : A) : Prop :=
  (∃ P : Polynomial ℂ, aeval s P = d) ∧
  ∀ a : A, ∃ n : ℕ, ∃ p : Polynomial ℂ, d^n * a = aeval s p

theorem Clears.list {s d : A} (h : Clears s d) (v : I → A) :
    ∃ n : ℕ, ∃ p : I → Polynomial ℂ, ∀ i, d^n * v i = aeval s (p i) := by
  obtain ⟨⟨P,hP⟩,one⟩ := h
  let k := fun i => Classical.choose (one (v i))
  obtain ⟨n,hn⟩ := bound k
  have each (i : I) : ∃ p : Polynomial ℂ, d^n * v i = aeval s p := by
    obtain ⟨r,hr⟩ : ∃ r : Polynomial ℂ, d^(k i) * v i = aeval s r :=
      Classical.choose_spec (one (v i))
    refine ⟨P^(n-k i)*r,?_⟩
    rw [map_mul,map_pow,hP,← hr,← mul_assoc,← pow_add,Nat.sub_add_cancel (Nat.le_of_lt (hn i))]
  exact ⟨n,fun i => Classical.choose (each i),fun i => Classical.choose_spec (each i)⟩

open Deletion.Parameter

theorem clear_base {ι : Type} [Fintype ι] [DecidableEq ι] (o e : ι) (w : ι → ℂ) :
    Clears (S o e w) (product o e w (S o e w)) := by
  let t := S o e w
  let D := product o e w t
  let P := product o e w (X : Polynomial ℂ)
  have hP : aeval t P = D := by
    unfold P
    rw [natural,aeval_X]
  refine ⟨⟨P,hP⟩,?_⟩
  intro a
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (pairIdeal o e w) a
  let q := Ideal.Quotient.mkₐ ℂ (pairIdeal o e w)
  change ∃ n : ℕ, ∃ p : Polynomial ℂ, D^n * q r = aeval t p
  induction r using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_⟩
    rw [pow_zero,one_mul,aeval_C]
    exact q.commutes c
  | add r u hr hu =>
    obtain ⟨m,p,hp⟩ := hr
    obtain ⟨n,v,hv⟩ := hu
    refine ⟨m+n,P^n*p + P^m*v,?_⟩
    rw [map_add,map_add,map_mul,map_mul,map_pow,map_pow,hP,← hp,← hv,pow_add]
    ring
  | mul_X r i hr =>
    obtain ⟨m,p,hp⟩ := hr
    rw [map_mul]
    cases i with
    | false =>
      refine ⟨m,p*X,?_⟩
      change D^m*(q r*t) = _
      rw [map_mul,aeval_X,← mul_assoc,hp]
    | true =>
      refine ⟨m+1,p,?_⟩
      have den : Bslot o e w * D = 1 := denominator o e w
      change D^(m+1)*(q r * Bslot o e w) = _
      calc
        _ = D^m * q r * (Bslot o e w * D) := by rw [pow_succ]; ring
        _ = _ := by rw [den,mul_one,hp]

end Comparison
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
