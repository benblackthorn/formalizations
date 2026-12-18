module

public import ConductorDescent.Statements.NineteenSplittings
import Mathlib.Data.List.Sort

/-!
# The fourteen partitions of forty
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

/-- List possible next primes in increasing order. Each step uses at least
five units of the total, so eight steps suffice. -/
private def parts : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, s => if s = 0 then [[]] else []
  | n + 1, p, s =>
    if s = 0 then [[]] else
      ((List.range (s+1)).filter fun q => decide (p ≤ q ∧ q.Prime)).flatMap fun q =>
        (parts n q (s-q)).map (q :: ·)

private theorem generated {L : List ℕ} {p n : ℕ}
    (ok : ∀ q ∈ L, p ≤ q ∧ q.Prime) (order : L.Pairwise (· ≤ ·))
    (lo : 5 ≤ p) (bound : L.sum ≤ 5*n) : L ∈ parts n p L.sum := by
  induction n generalizing p L with
  | zero =>
    cases L with
    | nil => simp [parts]
    | cons d R =>
      have := (ok d (by simp)).1
      rw [List.sum_cons] at bound
      omega
  | succ n ih =>
    cases L with
    | nil => simp [parts]
    | cons d R =>
      obtain ⟨hd,hp⟩ := ok d (by simp)
      obtain ⟨le,sorted⟩ := List.pairwise_cons.mp order
      rw [List.sum_cons] at bound ⊢
      rw [parts,ite_eq_right (by omega : d + R.sum ≠ 0)]
      refine List.mem_flatMap.mpr ⟨d,List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨hd,hp⟩⟩,?_⟩
      rw [Nat.add_sub_cancel_left]
      exact List.mem_map.mpr ⟨R, ih (fun q hq =>
        ⟨le q hq,(ok q (List.mem_cons_of_mem _ hq)).2⟩) sorted (by omega) (by omega),rfl⟩

private theorem sorted_40 : ∀ L ∈ fortyParts, L.Pairwise (· ≤ ·) := by decide +kernel

private theorem entries_40 :
    ∀ L ∈ fortyParts, (∀ q ∈ L, q.Prime ∧ 5 ≤ q) ∧ L.sum = 40 := by decide +kernel

private theorem collect {L : List ℕ} (ok : ∀ q ∈ L, q.Prime ∧ 5 ≤ q) (sum : L.sum = 40) :
    ∃ M ∈ fortyParts, L.Perm M := by
  let cmp := fun a b : ℕ => decide (a ≤ b)
  let M := L.mergeSort cmp
  have perm : M.Perm L := List.mergeSort_perm _ _
  have sorted : M.Pairwise (· ≤ ·) := by
    have tr : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have tot : ∀ a b, (cmp a b || cmp b a) = true := by
      simpa only [cmp,Bool.or_eq_true,decide_eq_true_eq] using (le_total (α := ℕ))
    simpa only [cmp,decide_eq_true_eq] using List.pairwise_mergeSort tr tot L
  have s := perm.sum_eq.trans sum
  have mem := generated (L := M) (p := 5) (n := 8)
    (fun q hq => (ok q (perm.mem_iff.mp hq)).symm) sorted le_rfl (by omega)
  rw [s,show parts 8 5 40 = fortyParts by decide +kernel] at mem
  exact ⟨_,mem,perm.symm⟩

end Order19

/-- All prime partitions of forty with parts at least five occur in (24.1),
with each partition displayed once. -/
theorem prime_parts_of_forty :
  fortyParts.length = 14 ∧
    (∀ L ∈ fortyParts, ∀ M ∈ fortyParts, L.Perm M → L = M) ∧ fortyParts.Nodup ∧
    ∀ L : List ℕ, ((∀ q ∈ L, q.Prime ∧ 5 ≤ q) ∧ L.sum = 40) ↔
      ∃ M ∈ fortyParts, L.Perm M := by
  refine ⟨rfl,?_,by decide +kernel,fun L => ⟨fun h => collect h.1 h.2,?_⟩⟩
  · intro L hL M hM
    exact List.Perm.eq_of_pairwise' (sorted_40 L hL) (sorted_40 M hM)
  rintro ⟨M,hM,p⟩
  obtain ⟨ok,sum⟩ := entries_40 M hM
  exact ⟨fun q hq => ok q (p.mem_iff.mp hq),p.sum_eq.trans sum⟩

theorem prime_parts_of_forty_statement : PrimePartsOfForty :=
  prime_parts_of_forty

end ConductorDescent.Statements
