module

public import Cyc22L198Chart
public import Cyc22EraseDegreePriceInterface

public section

namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
open Cyc22.LengthInterface.Nonresonant (V origin atlas)
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
  (off equation relations Address)
noncomputable section
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem atlas_rows (w : Weight) (z : Mark ⊕ Mark → R) :
    (∀ p ∈ Set.range (equation (V zeta) origin w), MvPolynomial.aeval z p = 0) ↔
    z (.inl origin) = 1 ∧
    (∀ m : Mark, z (.inl m) * z (.inr m) = algebraMap ℂ R (w m)) ∧
    (∀ c : Mark → ℂ, off (V zeta) c →
      (∑ m : Mark, algebraMap ℂ R (c m) * z (.inl m)) = 0) ∧
    (∀ v : V zeta, (∑ m : Mark, algebraMap ℂ R (v.val m) * z (.inr m)) = 0) := by
  have scalar (a : ℂ) : algebraMap ℂ ℂ a = a := rfl
  constructor
  · intro h
    have row (j : Address (V zeta)) :
        MvPolynomial.aeval z (equation (V zeta) origin w j) = 0 := h _ ⟨j, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [equation, map_sub, map_one, MvPolynomial.aeval_X, sub_eq_zero]
        using row (.inl none)
    · intro m
      simpa only [equation, map_sub, map_mul, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C, sub_eq_zero] using row (.inl (some m))
    · intro c hc
      simpa only [equation, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, scalar] using row (.inr (.inl ⟨c, hc⟩))
    · intro v
      simpa only [equation, map_sum, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.aeval_X, scalar] using row (.inr (.inr v))
  rintro ⟨anchor, prod, linear, dual⟩ p ⟨j, rfl⟩
  rcases j with (j | (c | v))
  · cases j with
    | none => simp only [equation, map_sub, map_one, MvPolynomial.aeval_X, anchor, sub_self]
    | some m =>
      simp only [equation, map_sub, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        prod, sub_self]
  · simpa only [equation, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, scalar] using linear c.val c.property
  · simpa only [equation, map_sum, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_C, scalar] using dual v

/-- Variable classes in the quotient for the Fourier chart relations. -/
abbrev raw (w : Weight) : Mark ⊕ Mark → atlas zeta w :=
  slot (relations (V zeta) origin w)

theorem raw_rows (w : Weight) :
    raw w (.inl origin) = 1 ∧
    (∀ m : Mark, raw w (.inl m) * raw w (.inr m) = algebraMap ℂ (atlas zeta w) (w m)) ∧
    (∀ c : Mark → ℂ, off (V zeta) c →
      (∑ m : Mark, algebraMap ℂ (atlas zeta w) (c m) * raw w (.inl m)) = 0) ∧
    (∀ v : V zeta, (∑ m : Mark, algebraMap ℂ (atlas zeta w) (v.val m) * raw w (.inr m)) = 0) := by
  apply (atlas_rows w (raw w)).mp
  intro p hp
  exact killed (relations (V zeta) origin w) p (Ideal.subset_span hp)

end
end RF.CyclicRootRoles.At22.CompareAtlas
