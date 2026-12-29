module

public import Cyc22CanonicalGenericChannels
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Fintype.EquivFin

public section

/-! Canonical rational order-11 cyclotomic realization for the actual C22 CRT root q^12. Use the
rational AdjoinRoot of cyclotomic 11 and lift its distinguished root to the supplied actual
target. Field and target algebra structures are named, not registered globally. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Field presentation by adjoining a root of the eleventh cyclotomic polynomial. -/
abbrev C22MatchedCyclotomic11 := AdjoinRoot (Polynomial.cyclotomic 11 ℚ)

/-- Field structure supplied by irreducibility of the eleventh cyclotomic polynomial. -/
@[expose, instance_reducible] def c22MatchedCyclotomic11Field : Field C22MatchedCyclotomic11 := by
  letI : Fact (Irreducible (Polynomial.cyclotomic 11 ℚ)) :=
    ⟨Polynomial.cyclotomic.irreducible_rat (by decide : (0 : ℕ) < 11)⟩
  infer_instance

attribute [local instance] c22MatchedCyclotomic11Field

/-- Distinguished root in the adjoined cyclotomic extension. -/
@[expose] def c22MatchedCyclotomic11Generator : C22MatchedCyclotomic11 :=
  AdjoinRoot.root (Polynomial.cyclotomic 11 ℚ)

/-- Evaluation at the actual positive prime-channel root. -/
@[expose] def c22MatchedCyclotomic11Embedding (q : C22ProjectiveRoot) :
    C22MatchedCyclotomic11 →ₐ[ℚ] ℂ :=
  AdjoinRoot.liftAlgHom (Polynomial.cyclotomic 11 ℚ) (Algebra.ofId ℚ ℂ)
    (c22ActualCRTPrimeRoot q) (by
      rw [Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic, ← Polynomial.IsRoot.def]
      exact (c22ActualCRTPrimeRoot_isPrimitiveRoot q).isRoot_cyclotomic
        (by decide : (0 : ℕ) < 11))

theorem c22MatchedCyclotomic11Embedding_generator (q : C22ProjectiveRoot) :
    c22MatchedCyclotomic11Embedding q c22MatchedCyclotomic11Generator =
        c22ActualCRTPrimeRoot q := by
  unfold c22MatchedCyclotomic11Embedding c22MatchedCyclotomic11Generator
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem c22MatchedCyclotomic11Embedding_injective (q : C22ProjectiveRoot) :
    Function.Injective (c22MatchedCyclotomic11Embedding q) :=
  (c22MatchedCyclotomic11Embedding q).toRingHom.injective

theorem c22MatchedCyclotomic11Generator_isPrimitiveRoot (q : C22ProjectiveRoot) :
    IsPrimitiveRoot c22MatchedCyclotomic11Generator 11 := by
  have h : IsPrimitiveRoot
      ((c22MatchedCyclotomic11Embedding q).toRingHom c22MatchedCyclotomic11Generator) 11 := by
    change IsPrimitiveRoot
      (c22MatchedCyclotomic11Embedding q c22MatchedCyclotomic11Generator) 11
    rw [c22MatchedCyclotomic11Embedding_generator]
    exact c22ActualCRTPrimeRoot_isPrimitiveRoot q
  exact h.of_map_of_injective (c22MatchedCyclotomic11Embedding q).toRingHom.injective

theorem c22MatchedCyclotomic11_infinite : Infinite C22MatchedCyclotomic11 :=
  Infinite.of_injective (algebraMap ℚ C22MatchedCyclotomic11)
    (algebraMap ℚ C22MatchedCyclotomic11).injective

theorem c22MatchedCyclotomic11Generator_adjoins_top :
    Algebra.adjoin ℚ ({c22MatchedCyclotomic11Generator} : Set C22MatchedCyclotomic11) = ⊤ :=
  AdjoinRoot.adjoinRoot_eq_top (f := Polynomial.cyclotomic 11 ℚ)

/-- Use as a local algebra for the exact-support descent receiver. -/
@[expose, instance_reducible] def c22MatchedCyclotomic11ComplexAlgebra (q : C22ProjectiveRoot) :
    Algebra C22MatchedCyclotomic11 ℂ :=
  (c22MatchedCyclotomic11Embedding q).toRingHom.toAlgebra

theorem c22MatchedCyclotomic11_algebraMap_generator (q : C22ProjectiveRoot) :
    let : Algebra C22MatchedCyclotomic11 ℂ := c22MatchedCyclotomic11ComplexAlgebra q
    algebraMap C22MatchedCyclotomic11 ℂ c22MatchedCyclotomic11Generator =
        c22ActualCRTPrimeRoot q := by
  change c22MatchedCyclotomic11Embedding q c22MatchedCyclotomic11Generator = c22ActualCRTPrimeRoot q
  exact c22MatchedCyclotomic11Embedding_generator q

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
