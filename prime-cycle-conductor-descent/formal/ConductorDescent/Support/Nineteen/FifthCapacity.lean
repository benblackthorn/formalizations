module

public import ConductorDescent.Support.Nineteen.LagTotals
import ConductorDescent.Support.Nineteen.SevenPhases
import ConductorDescent.Support.Nineteen.LagBudgets
import ConductorDescent.Interval.Primary
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Boundary.Splitting

/-!
# Counting cycles when every fifth component is trivial
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

namespace Order19

open Interval.Nineteen (Pair)
open Finset

variable {k : ℕ} {A B : Row} {R : Lags}

private theorem no_five (pair : Pair k A B) (lags : InverseLags k A B R)
    (one : ∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1)
    {t : Time} (ne : t ≠ 1) : number 5 (R t) = 0 := by
  have all (z) (hz : z ∈ rowBag (correctedList A B t)) : primaryProjection k 5 z = 1 := by
    have a (x) := (one x).1
    have b (x) := (one x).2
    unfold primaryProjection at a b ⊢
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    rcases i with (_ | x) | (_ | y) <;>
      simp only [correctedList,completedRow,Sum.elim_inl,Sum.elim_inr,Option.elim_none,
        Option.elim_some,mul_pow,← star_pow,a,b,one_pow,star_one,mul_one]
  by_contra! pos
  obtain ⟨⟨q,z⟩,hz,rfl⟩ := List.mem_map.mp (List.count_pos_iff.mp
    (Nat.pos_of_ne_zero pos : 0 < ((R t).map Prod.fst).count 5))
  have split := lags.2.1 t ne
  have sub := split.part hz
  have nz := letter_ne_zero pair.hk (split.1 _ hz).2.2
  have fixed := (projection_preserves_cycles.{0} k 5 pair.odd.pos Nat.prime_five
    (Pair_five pair)).2.2.2.2.2.2.2.2.1
  have prim := root_primitive 5 (by decide)
  have start := all z (Multiset.mem_of_le sub (cycle_mem Nat.prime_five nz rfl))
  have shifted := all (z * root 5) (Multiset.mem_of_le sub
    (cycle_mem Nat.prime_five nz (by rw [mul_pow,prim.pow_eq_one,mul_one])))
  rw [show primaryProjection k 5 (z * root 5) =
      primaryProjection k 5 z * primaryProjection k 5 (root 5) from mul_pow _ _ _,
    start,one_mul,fixed _ prim.pow_eq_one] at shifted
  exact prim.ne_one (by decide) shifted

private theorem short_without_five :
    ∀ M ∈ fortyParts, M.count 5 = 0 → 1 ≤ M.count 11 → M.length ≤ 4 := by
  decide +kernel

theorem fifth_capacity (pair : Pair k A B) (lags : InverseLags k A B R)
    (m : Mixed k 7 11 A)
    (one : ∀ x, primaryProjection k 5 (A x) = 1 ∧ primaryProjection k 5 (B x) = 1) :
    (∀ t, number 5 (R t) = 0 ∧ nonbase (R t) ≤ 2) ∧ totalNonbase R ≤ 36 := by
  have bound (t) : number 5 (R t) = 0 ∧ nonbase (R t) ≤ 2 := by
    by_cases ne : t = 1
    · simp [ne,lags.1,number,nonbase]
    have zero := no_five pair lags one ne
    obtain ⟨M,mem,len,count⟩ := lags.selections pair ne
    have h := short_without_five M mem ((count 5).symm.trans zero)
      ((lags.positive pair m ne).trans_eq (count 11))
    have := correction_size pair lags ne
    exact ⟨zero,by omega⟩
  have h := sum_le_sum (s := offlags) fun t _ => (bound t).2
  rw [sum_const,offlags_card,← nonbase_sum lags] at h
  exact ⟨bound,h⟩

end Order19

end ConductorDescent.Statements
