module

public import BHMainRelativeStatement
public import BHP8ArrayGeometry

/-! Order and level minimality at the opening example. Only the two
classification statements are external inputs. Orders are positive, with
the row and column used for dephasing chosen independently. -/

public section

noncomputable section

namespace BHMinimality

open BHT11Amplify (full rational hadamard gap)
open BHT11Levels (attainable)
open BHMainRelative (cut)
open BHPrintedPair.P8 (positive base)
open scoped ComplexConjugate

/-- Fourier matrix using the positive primitive root. -/
@[expose] def primeMatrix (p : ℕ) : Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun i j => positive p ^ (i * j).val

/-- Independent bijections of the two axes and row and column phases. -/
@[expose] def Monomial {I J : Type} (H : Matrix I I ℂ) (A : Matrix J J ℂ) : Prop :=
  ∃ (e f : I ≃ J) (r c : I → ℂ), (∀ i, r i * conj (r i) = 1) ∧
    (∀ j, c j * conj (c j) = 1) ∧ ∀ i j, H i j = r i * A (e i) (f j) * c j

/-- The dephased order-four family, including the real points. -/
@[expose] def family (c : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1,1,1,1],![1,c,-1,-c],![1,-1,1,-1],![1,-c,-1,c]]

/-- Classification of the orders two through four used from Craigen, Theorem 1. -/
@[expose] def craigen : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    (Fintype.card I = 2 → Monomial H (primeMatrix 2)) ∧
    (Fintype.card I = 3 → Monomial H (primeMatrix 3)) ∧
    (Fintype.card I = 4 → ∃ c : ℂ, c * conj c = 1 ∧ Monomial H (family c))

/-- Classification of order five used from Haagerup, also
Matolcsi, Ruzsa and Weiner, Proposition 2.1. -/
@[expose] def haagerup : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I = 5 → Monomial H (primeMatrix 5)

/-- No gap, for the full tangent and for every choice of the two marked axes. -/
@[expose] def EqualRanks {I : Type} [Fintype I] (H : Matrix I I ℂ) : Prop :=
  full Complex.ofRealHom H = rational H ∧
    ∀ a b, cut Complex.ofRealHom H a b = cut (Rat.castHom ℂ) H a b

/-- The row coefficients, after removing a nonzero scalar, are rational
linear combinations of 1 and c. -/
@[expose] def fourRows : Prop :=
  ∀ c : ℂ, c * conj c = 1 → ∀ i k : Fin 4, i ≠ k →
    ∃ (a : ℂ) (L M : Fin 4 → ℚ), a ≠ 0 ∧ ∀ j,
      family c i j * conj (family c k j) = a * ((L j : ℂ) + c * (M j : ℂ))

/-- Prime Fourier matrices have zero dephased defects over both fields. -/
@[expose] def primeFourier : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ZMod p),
    cut Complex.ofRealHom (primeMatrix p) a b = 0 ∧
      cut (Rat.castHom ℂ) (primeMatrix p) a b = 0

/-- A vanishing sum of p-th roots has length divisible by the prime p. -/
@[expose] def primeLength : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {I : Type} [Fintype I] (z : I → ℂ),
    (∀ j, z j ^ p = 1) → (∑ j, z j) = 0 → p ∣ Fintype.card I

/-- The two small prime alphabets are impossible at order six, even after
rephasing. Every smaller attainable level forces equal defects. -/
@[expose] def smallLevels : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I = 6 →
    5 ∉ attainable H ∧ 7 ∉ attainable H ∧ ∀ k ∈ attainable H, k < 8 → EqualRanks H

/-- Order six and exact level eight at order six are both attained by (1). -/
@[expose] def witness : Prop :=
  hadamard base ∧ IsLeast (attainable base) 8 ∧ gap base = 3

/-- The least exact level giving a strict gap at order six. -/
@[expose] def leastLevel : Prop :=
  IsLeast {k : ℕ | ∃ H : Matrix (Fin 6) (Fin 6) ℂ,
    hadamard H ∧ IsLeast (attainable H) k ∧ 0 < gap H} 8

/-- No complex Hadamard of positive order below six has unequal defects,
and six is the least positive order with a strict gap. -/
@[expose] def leastOrder : Prop :=
  (∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ), hadamard H →
    Fintype.card I < 6 → EqualRanks H) ∧
  IsLeast {n : ℕ | 0 < n ∧ ∃ H : Matrix (Fin n) (Fin n) ℂ,
    hadamard H ∧ 0 < gap H} 6

/-- Only order minimality uses the cited classifications. -/
@[expose] def claim : Prop :=
  fourRows ∧ (∀ c : ℂ, c * conj c = 1 → EqualRanks (family c)) ∧
    primeFourier ∧ primeLength ∧ smallLevels ∧ witness ∧ leastLevel ∧
    (craigen → haagerup → leastOrder)

end BHMinimality
end
