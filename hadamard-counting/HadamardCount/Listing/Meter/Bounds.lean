/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Meter.ProgramRates
import HadamardCount.Listing.Program.PrefixCount

/-!
# Bounds for the listing program

`ProgramBounds` states the bounds of Theorem 5.1 for `program`, with explicit polynomials,
on every input. Its output lists each matrix of `boundedRealizations D B G` exactly once
and nothing else; with any output function the final output state is the right fold of that
list. The space is at most `programSpacePoly` plus the bits of a finite entry bound. The time
is at most `programTimePolynomial` times the exponential rate plus `boundSurcharge B`: with
the rate `n^2 / log(3+n)` under the per-row cap and, with one constant, for signs and
ternary entries; with the rate `n^2 (log log(3+n))^2 / log(3+n)` when `tr G ≤ K^2 n^2`.
`programTimePolynomial_explicitTime` is the time bound with the explicit polynomial: `T`
times `programTimePolynomial` plus `boundSurcharge B`, when every principal submatrix of `G`
on distinct rows has at most `N` realizations over the alphabet and `(2E+1)^n N ≤ T`; it
uses no counting theorem. Writing the output costs the program its charges; what the output
function does with a matrix is not counted. `program_spec_of_counts` proves `ProgramBounds`
from the per-row bound of Theorem 3.1 and the trace-cap bound of Theorem 3.3.
-/

public section


namespace HadamardCount.Listing
open Instructions

/-- The time polynomial of Theorem 5.1: `programTimePoly` plus `4`, the term
`4 (boundBits B + 1)^2` of the time bound when the entry bound is absent and
`boundBits B = 0`. -/
@[expose] def programTimePolynomial (m n b : ℕ) : ℕ := programTimePoly m n b + 4

/-- The additive time term of Theorem 5.1: `4 (boundBits B + 1)^2` for a finite entry bound,
which the program reads once, and `0` when the bound is absent. -/
@[expose] def boundSurcharge (B : Option ℕ) : ℕ :=
  B.elim 0 (fun b => 4*(boundBits (some b)+1)^2)

theorem programTimePolynomial_polynomial : Polynomial3 programTimePolynomial :=
  programTimePoly_poly.add (.const 4)

private theorem charge_bound {x T : ℝ} (p : ℕ) (B : Option ℕ) (hT : 1 ≤ T)
    (hx : x ≤ T*(p:ℝ)+4*((boundBits B:ℝ)+1)^2) :
    x ≤ T*((p+4:ℕ):ℝ)+(boundSurcharge B:ℝ) := by
  cases B with
  | none =>
    have hx' : x ≤ T*(p:ℝ)+4 := by simpa [boundBits] using hx
    rw [show boundSurcharge none = 0 from rfl, Nat.cast_zero, add_zero]
    push_cast
    nlinarith
  | some b =>
    change x ≤ T*((p+4:ℕ):ℝ)+((4*(boundBits (some b)+1)^2:ℕ):ℝ)
    push_cast
    nlinarith

theorem program_empty_iff {m : ℕ} (n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) :
    (program n D B G List.cons []).outputState = [] ↔
      ¬ ∃ A : ZMat m n, A ∈ boundedRealizations D B G := by
  have hm := (program_correct n D B G).2
  constructor
  · rintro he ⟨A,hA⟩
    have h := (hm A).2 hA
    simp only [he, List.not_mem_nil] at h
  · intro h
    cases he : (program n D B G List.cons []).outputState with
    | nil => rfl
    | cons a as =>
      exfalso
      apply h
      exact ⟨a, (hm a).1 (by simp [he])⟩

theorem programTimePolynomial_perRowTime (hs : Counting.MultiscalePerRowBound) (K : ℝ)
    (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      PerRowCap n G K → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*(n:ℝ)^2/Real.log (3+(n:ℝ)))*(programTimePolynomial m n (gramBits G):ℝ)+
        (boundSurcharge B:ℝ) := by
  obtain ⟨C,hC,h⟩ := program_perRowTime hs K hk
  refine ⟨C,hC,?_⟩
  intro m n D B G hcap σ emit s
  rw [mul_div_assoc]
  exact charge_bound _ B (Real.one_le_exp (mul_nonneg hC.le (perRowRate_nonneg n)))
    (h D B G emit s hcap)

theorem programTimePolynomial_finiteTime (hs : Counting.MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      (D = .sign ∨ D = .ternary) → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*(n:ℝ)^2/Real.log (3+(n:ℝ)))*(programTimePolynomial m n (gramBits G):ℝ)+
        (boundSurcharge B:ℝ) := by
  obtain ⟨C,hC,h⟩ := program_finiteTime hs
  refine ⟨C,hC,?_⟩
  intro m n D B G hD σ emit s
  rw [mul_div_assoc]
  exact charge_bound _ B (Real.one_le_exp (mul_nonneg hC.le (perRowRate_nonneg n)))
    (h D B G emit s hD)

theorem programTimePolynomial_traceTime (hs : Counting.MultiscalePerRowBound)
    (ht : Counting.SingleScaleTraceCapBound) (K : ℝ) (hk : 1≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      ((Matrix.trace G:ℤ):ℝ) ≤ K^2*(n:ℝ)^2 → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*((n:ℝ)^2*Real.log (Real.log (3+(n:ℝ)))^2/Real.log (3+(n:ℝ))))*
          (programTimePolynomial m n (gramBits G):ℝ)+(boundSurcharge B:ℝ) := by
  obtain ⟨C,hC,h⟩ := program_traceTime hs ht K hk
  refine ⟨C,hC,?_⟩
  intro m n D B G hcap σ emit s
  exact charge_bound _ B (Real.one_le_exp (mul_nonneg hC.le (traceCapRate_nonneg n)))
    (h D B G emit s hcap)

/-- The time bound with the explicit polynomial `programTimePolynomial`. If every principal
submatrix of `G` on distinct rows has at most `N` realizations over the alphabet `D` within entry
cap `C`, and
`(2E+1)^n N ≤ T` with `T ≥ 1` for the clipped entry bound `E`, then the time is at most
`T * programTimePolynomial m n (gramBits G) + boundSurcharge B`. The passing prefixes of
either search are such realizations, and the clipped entry bound of the pivot search is at
most `E`. -/
theorem programTimePolynomial_entryBoundedTime {m n : ℕ} (D : Alphabet) (B : Option ℕ)
    (G : ZMat m m) (C : Option ℕ) (hC : ∀ c, C = some c → clippedBound D B G ≤ c)
    {N T : ℝ}
    (hN : ∀ (j : ℕ) (L : Fin j → Fin m), Function.Injective L →
      ((boundedRealizations D C (G.submatrix L L) : Set (ZMat j n)).ncard : ℝ) ≤ N)
    (hprod : (((radix (clippedBound D B G))^n : ℕ) : ℝ)*N ≤ T) (hT : 1≤T)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    ((program n D B G emit s).time:ℝ) ≤
      T*(programTimePolynomial m n (gramBits G):ℝ)+(boundSurcharge B:ℝ) := by
  have hN0 : 0 ≤ N :=
    (Nat.cast_nonneg _).trans (hN 0 Fin.elim0 (Function.injective_of_subsingleton _))
  have search {r : ℕ} (L : Fin r → Fin m) (hL : Function.Injective L) :
      (bitTime n D (some (clippedBound D B G)) (G.submatrix L L):ℝ) ≤
        T*(timePolynomial r n (gramBits (G.submatrix L L)):ℝ)+
        4*((boundBits (some (clippedBound D B G)):ℝ)+1)^2 := by
    have hE : clippedBound D (some (clippedBound D B G)) (G.submatrix L L) ≤ clippedBound D B G :=
      (clippedBound_le_clip D _ _).trans (min_le_right _ _)
    apply time_of_product D (some (clippedBound D B G)) (G.submatrix L L) hT
    · intro j hj
      have h := hN j (L ∘ Fin.castLE hj.le) (hL.comp (Fin.castLE_injective hj.le))
      rw [←Matrix.submatrix_submatrix] at h
      exact (Nat.cast_le.mpr
        (prefixes_length_le_entryBoundedRealizations _ n D _ C
          (fun c hc => hE.trans (hC c hc)) hj.le)).trans h
    · have hr : (radix (clippedBound D (some (clippedBound D B G)) (G.submatrix L L)))^n ≤
          (radix (clippedBound D B G))^n :=
        Nat.pow_le_pow_left (by unfold radix; omega) n
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) hN0).trans hprod
  apply charge_bound _ B hT
  apply program_time_trans D B G emit s T hT
  · simpa only [Matrix.submatrix_id_id] using search id Function.injective_id
  · intro P hP _
    have hc := Elimination.certifiedPlan_sound hP
    exact minor_time_charge D G P.row _ hc.2.1 (radius_le_maxEntry D B G) hT
      (search P.row hc.2.2.1)

end HadamardCount.Listing

namespace HadamardCount.Listing
open Instructions

/-- The time bound with the explicit polynomial `programTimePolynomial`. If every principal
submatrix of `G` on distinct rows has at most `N` realizations over the alphabet `D`, and
`(2E+1)^n N ≤ T` with `T ≥ 1` for the clipped entry bound `E`, then the time is at most
`T * programTimePolynomial m n (gramBits G) + boundSurcharge B`. The passing prefixes of
either search are such realizations, and the clipped entry bound of the pivot search is at
most `E`. -/
theorem programTimePolynomial_explicitTime {m n : ℕ} (D : Alphabet) (B : Option ℕ)
    (G : ZMat m m) {N T : ℝ}
    (hN : ∀ (j : ℕ) (L : Fin j → Fin m), Function.Injective L →
      ((boundedRealizations D none (G.submatrix L L) : Set (ZMat j n)).ncard : ℝ) ≤ N)
    (hprod : (((radix (clippedBound D B G))^n : ℕ) : ℝ)*N ≤ T) (hT : 1≤T)
    {σ : Type} (emit : ZMat m n → σ → σ) (s : σ) :
    ((program n D B G emit s).time:ℝ) ≤
      T*(programTimePolynomial m n (gramBits G):ℝ)+(boundSurcharge B:ℝ) :=
  programTimePolynomial_entryBoundedTime D B G none (by simp) hN hprod hT emit s

/-- Theorem 5.1 for `program` with explicit polynomials, on every input: `m` rows and `n`
columns (zero and `m > n` included), an alphabet `D`, an entry bound `B` and `G : ZMat m m`.
The output lists each matrix of `boundedRealizations D B G` exactly once and nothing else,
and is empty exactly when that set is; the output state is the right fold of that list; the
space is at most `programSpacePoly m n (gramBits G) + boundBits B`. The time is at most
`exp (C n^2 / log(3+n)) * programTimePolynomial m n (gramBits G) + boundSurcharge B` under
the per-row cap, and for signs and ternary entries with one constant `C`; it is at most
`exp (C n^2 (log log(3+n))^2 / log(3+n)) * programTimePolynomial m n (gramBits G) +
boundSurcharge B` when `tr G ≤ K^2 n^2`. The last conjunct is the explicit time bound of
`programTimePolynomial_explicitTime`. Both polynomials are evaluations of polynomials in
three variables with natural coefficients. -/
@[expose] def ProgramBounds : Prop :=
    (∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      (program n D B G List.cons []).outputState.Nodup ∧
      (∀ A : ZMat m n,
        A ∈ (program n D B G List.cons []).outputState ↔ A ∈ boundedRealizations D B G) ∧
      ((program n D B G List.cons []).outputState = [] ↔
        ¬ ∃ A : ZMat m n, A ∈ boundedRealizations D B G)) ∧
    (∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
      {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      (program n D B G emit s).outputState =
        (program n D B G List.cons []).outputState.foldr emit s) ∧
    (∃ P : MvPolynomial (Fin 3) ℕ,
      ∀ x y z, MvPolynomial.eval ![x, y, z] P = programSpacePoly x y z) ∧
    (∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m)
      {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      (program n D B G emit s).space ≤ programSpacePoly m n (gramBits G)+boundBits B) ∧
    (∃ P : MvPolynomial (Fin 3) ℕ, ∀ x y z,
      MvPolynomial.eval ![x, y, z] P = programTimePolynomial x y z) ∧
    (∀ K : ℝ, 1≤K → ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      PerRowCap n G K → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*(n:ℝ)^2/Real.log (3+(n:ℝ)))*(programTimePolynomial m n (gramBits G):ℝ)+
        (boundSurcharge B:ℝ)) ∧
    (∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      (D = .sign ∨ D = .ternary) → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*(n:ℝ)^2/Real.log (3+(n:ℝ)))*(programTimePolynomial m n (gramBits G):ℝ)+
        (boundSurcharge B:ℝ)) ∧
    (∀ K : ℝ, 1≤K → ∃ C : ℝ, 0<C ∧ ∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m),
      ((Matrix.trace G:ℤ):ℝ) ≤ K^2*(n:ℝ)^2 → ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        Real.exp (C*((n:ℝ)^2*Real.log (Real.log (3+(n:ℝ)))^2/Real.log (3+(n:ℝ))))*
          (programTimePolynomial m n (gramBits G):ℝ)+(boundSurcharge B:ℝ)) ∧
    (∀ (m n : ℕ) (D : Alphabet) (B : Option ℕ) (G : ZMat m m) (N T : ℝ),
      (∀ (j : ℕ) (L : Fin j → Fin m), Function.Injective L →
        ((boundedRealizations D none (G.submatrix L L) : Set (ZMat j n)).ncard : ℝ) ≤ N) →
      (((radix (clippedBound D B G))^n : ℕ) : ℝ)*N ≤ T → 1≤T →
      ∀ {σ : Type} (emit : ZMat m n → σ → σ) (s : σ),
      ((program n D B G emit s).time:ℝ) ≤
        T*(programTimePolynomial m n (gramBits G):ℝ)+(boundSurcharge B:ℝ))

/-- `ProgramBounds` follows from the per-row bound of Theorem 3.1 and the trace-cap bound of
Theorem 3.3. -/
theorem program_spec_of_counts (hs : Counting.MultiscalePerRowBound)
    (ht : Counting.SingleScaleTraceCapBound) : ProgramBounds := by
  refine ⟨?_,?_,programSpacePoly_poly.exists_mvPolynomial,?_,
    programTimePolynomial_polynomial.exists_mvPolynomial,programTimePolynomial_perRowTime hs,
    programTimePolynomial_finiteTime hs,programTimePolynomial_traceTime hs ht,?_⟩
  · intro m n D B G
    exact ⟨(program_correct n D B G).1,(program_correct n D B G).2,program_empty_iff n D B G⟩
  · intro m n D B G σ emit s
    exact program_fold n D B G emit s
  · intro m n D B G σ emit s
    exact program_space n D B G emit s
  · intro m n D B G N T hN hprod hT σ emit s
    exact programTimePolynomial_explicitTime D B G hN hprod hT emit s

end HadamardCount.Listing
