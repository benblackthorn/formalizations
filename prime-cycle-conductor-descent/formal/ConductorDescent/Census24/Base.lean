module

public import ConductorDescent.Applications.CensusWords
import ConductorDescent.Applications.RootPowers
import ConductorDescent.Applications.NativeTests
import ConductorDescent.Boundary.Roots

/-!
# An upper bound on the number of valid exponent pairs suffices

The exhibited family already supplies the reverse inequality,
the classes and the conjugating half-turn.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- The two row contents and all pooled difference constraints. -/
@[expose]
noncomputable def solutions : Finset Words := (Set.toFinite {P | Valid P}).toFinset

private theorem words {ζ : ℂ} (prim : IsPrimitiveRoot ζ 5)
    {A B : CyclicTime 24 → ℂ} (h : (A,B) ∈ normalizedPairs 5 (CyclicTime 24)) :
    ∃ P, Valid P ∧ evaluate ζ P = (A,B) := by
  obtain ⟨e,he⟩ := row_exponents (W := A) prim h.1.1
  obtain ⟨f,hf⟩ := row_exponents (W := B) prim h.1.2.1
  let P : Words := (fun i => e (Multiplicative.ofAdd i),fun i => f (Multiplicative.ofAdd i))
  have eq : evaluate ζ P = (A,B) := Prod.ext (funext he).symm (funext hf).symm
  have ok : Valid P := by
    have lifted : evaluate ζ P ∈ normalizedPairs 5 (CyclicTime 24) := by rwa [eq]
    have hist := (normalized_iff_flat_counts Nat.prime_five prim
      (h := 5) (by simp [CyclicTime]) (digits P.1) (digits P.2)).mp lifted
    exact ⟨hist.1,hist.2.1,hist.2.2⟩
  exact ⟨P,ok,eq⟩

private theorem represented {ζ : ℂ} (prim : IsPrimitiveRoot ζ 5) :
    normalizedPairs 5 (CyclicTime 24) ⊆ evaluate ζ '' {P | Valid P} := by
  rintro ⟨A,B⟩ h
  exact words prim h

theorem upper (bound : solutions.card ≤ 405504) :
    (normalizedPairs 5 (CyclicTime 24)).encard ≤ 405504 := by
  have sub := represented (Boundary.root_primitive 5 (by decide))
  refine (Set.encard_mono sub).trans ?_
  refine (Set.encard_image_le _ _).trans ?_
  have eq : {P | Valid P} = (solutions : Set Words) := by ext; simp [solutions]
  rw [eq, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast bound

end ConductorDescent.Census24
