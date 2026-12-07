/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation

/-!
# Polynomials in three size parameters

`Polynomial3 f` says that `f : ℕ → ℕ → ℕ → ℕ` is a polynomial with natural coefficients,
built from the three variables and constants by sums, products and fixed powers.
`Polynomial3.exists_mvPolynomial` gives a polynomial in `MvPolynomial (Fin 3) ℕ` whose
evaluation at `(x, y, z)` is `f x y z`, and the `IsPolynomial3` typeclass synthesizes
`Polynomial3` derivations for explicit cost expressions.
-/

public section


namespace HadamardCount.Listing

/-- Inductive predicate that a three-argument function `ℕ → ℕ → ℕ → ℕ` is a polynomial with
natural coefficients. -/
inductive Polynomial3 : (ℕ → ℕ → ℕ → ℕ) → Prop where
  | first : Polynomial3 (fun x _ _ => x)
  | second : Polynomial3 (fun _ y _ => y)
  | third : Polynomial3 (fun _ _ z => z)
  | const (c : ℕ) : Polynomial3 (fun _ _ _ => c)
  | add {f g} : Polynomial3 f → Polynomial3 g → Polynomial3 (fun x y z => f x y z + g x y z)
  | mul {f g} : Polynomial3 f → Polynomial3 g → Polynomial3 (fun x y z => f x y z * g x y z)
  | pow {f} (k : ℕ) : Polynomial3 f → Polynomial3 (fun x y z => f x y z ^ k)

/-- A `Polynomial3` function is the evaluation of a polynomial in three variables with
natural coefficients. -/
theorem Polynomial3.exists_mvPolynomial {f : ℕ → ℕ → ℕ → ℕ} (h : Polynomial3 f) :
    ∃ P : MvPolynomial (Fin 3) ℕ, ∀ x y z, MvPolynomial.eval ![x, y, z] P = f x y z := by
  induction h with
  | first => exact ⟨.X 0,fun x y z => by simp⟩
  | second => exact ⟨.X 1,fun x y z => by simp⟩
  | third => exact ⟨.X 2,fun x y z => by simp⟩
  | const c => exact ⟨.C c,fun x y z => by simp⟩
  | add _ _ ihf ihg =>
    obtain ⟨P,hP⟩ := ihf; obtain ⟨Q,hQ⟩ := ihg
    exact ⟨P+Q,fun x y z => by simp [hP,hQ]⟩
  | mul _ _ ihf ihg =>
    obtain ⟨P,hP⟩ := ihf; obtain ⟨Q,hQ⟩ := ihg
    exact ⟨P*Q,fun x y z => by simp [hP,hQ]⟩
  | pow k _ ih =>
    obtain ⟨P,hP⟩ := ih
    exact ⟨P^k,fun x y z => by simp [hP]⟩

/-- Typeclass witness for `Polynomial3`, used to synthesize derivations for explicit cost
expressions built from the three parameters, constants, sums, products and fixed powers. -/
class IsPolynomial3 (f : ℕ → ℕ → ℕ → ℕ) : Prop where
  proof : Polynomial3 f

scoped instance : IsPolynomial3 (fun x _ _ => x) := ⟨.first⟩
scoped instance : IsPolynomial3 (fun _ y _ => y) := ⟨.second⟩
scoped instance : IsPolynomial3 (fun _ _ z => z) := ⟨.third⟩
scoped instance (priority := low) (c : ℕ) : IsPolynomial3 (fun _ _ _ => c) := ⟨.const c⟩

scoped instance {f g} [IsPolynomial3 f] [IsPolynomial3 g] :
    IsPolynomial3 (fun x y z => f x y z + g x y z) :=
  ⟨IsPolynomial3.proof.add IsPolynomial3.proof⟩

scoped instance {f g} [IsPolynomial3 f] [IsPolynomial3 g] :
    IsPolynomial3 (fun x y z => f x y z * g x y z) :=
  ⟨IsPolynomial3.proof.mul IsPolynomial3.proof⟩

scoped instance {f} (k : ℕ) [IsPolynomial3 f] :
    IsPolynomial3 (fun x y z => f x y z ^ k) :=
  ⟨IsPolynomial3.proof.pow k⟩

/-- Extract a `Polynomial3` derivation from an `IsPolynomial3` instance. -/
theorem polynomial3_of_inst {f : ℕ → ℕ → ℕ → ℕ} [IsPolynomial3 f] : Polynomial3 f :=
  IsPolynomial3.proof

end HadamardCount.Listing
