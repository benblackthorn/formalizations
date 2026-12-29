module

public import Cyc22FactorialPrimeMinor
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- A short Lucas witness. No trial-division proof proportional to the square root. -/
theorem c22Orbit_factorialPrime : Nat.Prime 39916801 := by
  apply lucas_primality 39916801 (26 : ZMod 39916801)
  · change (26 : ZMod 39916801) ^ 39916800 = 1
    reduce_mod_char
  · intro q hq hd
    have hsmall : q ≤ 11 := by
      apply hq.dvd_factorial.mp
      rw [show Nat.factorial 11 = 39916801 - 1 from by decide]
      exact hd
    have casesSmall : ∀ t : Fin 12, Nat.Prime t.val →
        t.val = 2 ∨ t.val = 3 ∨ t.val = 5 ∨ t.val = 7 ∨ t.val = 11 := by decide
    have hcases : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 :=
      casesSmall ⟨q, Nat.lt_succ_of_le hsmall⟩ hq
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · change (26 : ZMod 39916801) ^ 19958400 ≠ 1
      rw [show (26 : ZMod 39916801) ^ 19958400 = 39916800 from by reduce_mod_char]
      decide
    · change (26 : ZMod 39916801) ^ 13305600 ≠ 1
      rw [show (26 : ZMod 39916801) ^ 13305600 = 21372861 from by reduce_mod_char]
      decide
    · change (26 : ZMod 39916801) ^ 7983360 ≠ 1
      rw [show (26 : ZMod 39916801) ^ 7983360 = 26212424 from by reduce_mod_char]
      decide
    · change (26 : ZMod 39916801) ^ 5702400 ≠ 1
      rw [show (26 : ZMod 39916801) ^ 5702400 = 16727833 from by reduce_mod_char]
      decide
    · change (26 : ZMod 39916801) ^ 3628800 ≠ 1
      rw [show (26 : ZMod 39916801) ^ 3628800 = 15765807 from by reduce_mod_char]
      decide

/-- Retain the actual labelled subtype indexing on both shores. -/
@[expose] def c22OrbitFieldTable (j : Fin 10) (U V : Finset (Fin 22)) :
    Matrix (↥U) (↥V) (ZMod 39916801) :=
  fun u v => (-c22OrbitRho j) ^ (u.val.val * v.val.val)

private theorem c22Orbit_select_columns {K α β : Type} [Field K]
    [Fintype α] (A : Matrix α β K) (k : ℕ) (hk : A.rank = k) :
    ∃ c : Fin k → β, (A.submatrix id c).rank = k := by
  classical
  subst k
  rw [← A.finrank_span_range_col]
  obtain ⟨g, hg, hs, _⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.col)
  let c := fun i => Classical.choose (hg i)
  have hc : (A.submatrix id c).col = g := by
    funext i
    exact Classical.choose_spec (hg i)
  refine ⟨c, ?_⟩
  rw [← Matrix.finrank_span_range_col, hc, hs]

/-- Select a full-rank square minor, including the rank-zero case. -/
private theorem c22Orbit_full_minor {K α β : Type} [Field K] [Fintype α]
    (A : Matrix α β K) :
    ∃ (r : Fin A.rank → α) (c : Fin A.rank → β), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := c22Orbit_select_columns A A.rank rfl
  let B := A.submatrix id c
  have hb : B.transpose.rank = A.rank := by
    rw [Matrix.rank_transpose]
    exact hc
  obtain ⟨r, hr⟩ := c22Orbit_select_columns B.transpose A.rank hb
  let D := A.submatrix r c
  have hD : D.transpose.rank = A.rank := hr
  have he : D.rank = Fintype.card (Fin A.rank) := by
    rw [← Matrix.rank_transpose D, hD, Fintype.card_fin]
  have hu := Matrix.mulVec_surjective_iff_isUnit.mp
    (Matrix.mulVec_surjective_iff_rank_eq_card.mpr he)
  exact ⟨r, c, (D.isUnit_iff_isUnit_det.mp hu).ne_zero⟩

private theorem c22Orbit_minor_bound {K α β : Type} [Field K] [Fintype β]
    {A : Matrix α β K} {n : ℕ} {r : Fin n → α} {c : Fin n → β}
    (h : (A.submatrix r c).det ≠ 0) : n ≤ A.rank := by
  have hle := Matrix.rank_submatrix_le A r c
  rw [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at hle
  exact hle

/-- Every upper bound is tested on every specialization. Pivot positions need
not agree across the ten specializations in the same finite field. -/
theorem c22OrderedFourierMinor_rank_le_iff_allTen (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) (hU : U.card ≤ 11) (k : ℕ) :
    (c22OrderedFourierMinor q U V).rank ≤ k ↔
      ∀ j : Fin 10, (c22OrbitFieldTable j U V).rank ≤ k := by
  let : Fact (Nat.Prime 39916801) := ⟨c22Orbit_factorialPrime⟩
  let A := c22OrderedFourierMinor q U V
  let B := fun j => c22OrbitFieldTable j U V
  have hcard : Fintype.card (↥U) ≤ 11 := by simpa using hU
  have htest {n : ℕ} (hn : n ≤ 11) (r : Fin n → ↥U) (c : Fin n → ↥V) :
      (A.submatrix r c).det = 0 ↔ ∀ j : Fin 10, ((B j).submatrix r c).det = 0 :=
    c22OrderedFourierMinor_submatrix_det_zero_iff_allTen q U V hn r c
  constructor
  · intro h j
    obtain ⟨r, c, hd⟩ := c22Orbit_full_minor (B j)
    have hn := (B j).rank_le_card_height.trans hcard
    have hA : (A.submatrix r c).det ≠ 0 := fun he => hd ((htest hn r c).mp he j)
    exact (c22Orbit_minor_bound hA).trans h
  · intro h
    obtain ⟨r, c, hd⟩ := c22Orbit_full_minor A
    have hn := A.rank_le_card_height.trans hcard
    by_contra hbad
    apply hd
    apply (htest hn r c).mpr
    intro j
    by_contra hne
    exact hbad ((c22Orbit_minor_bound hne).trans (h j))

/-- The terminal operation in the rectangular verifier, on the native matrix. -/
theorem c22OrderedFourierMinor_rank_eq_maxTen (q : C22ProjectiveRoot)
    (U V : Finset (Fin 22)) (hU : U.card ≤ 11) :
    (c22OrderedFourierMinor q U V).rank =
      Finset.univ.sup (fun j : Fin 10 => (c22OrbitFieldTable j U V).rank) := by
  apply le_antisymm
  · apply (c22OrderedFourierMinor_rank_le_iff_allTen q U V hU _).mpr
    intro j
    exact Finset.le_sup (f := fun t : Fin 10 => (c22OrbitFieldTable t U V).rank)
      (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ => ?_
    exact (c22OrderedFourierMinor_rank_le_iff_allTen q U V hU _).mp le_rfl j

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
