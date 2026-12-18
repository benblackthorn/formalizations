module

public import ConductorDescent.Census24.OddSumCondition
public import Mathlib.Data.List.Sublists

/-!
# Choosing triples from a completed row

Read each nonzero projected digit of the odd column as a
three-term sublist of the five completed labels. Reordering
these occurrences has no effect on either matching condition.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

namespace Parity

/-- All three-term sublists with duplicates removed. -/
@[expose]
def triples (xs : List ℕ) := ((0::xs).sublistsLen 3).dedup

variable {q : ℕ} {u : Word q} {xs : Slots q}

/-- A list of canonical residues representing a projected digit. -/
@[expose]
def Realizes (hq : q.Coprime 5) (u : Word q) (d : ZMod 5) (l : List ℕ) : Prop :=
  ∃ ys : Slots q, ys.map ZMod.val = l ∧ ∀ x, ys.count x = pick hq u d x

private theorem choose {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ)
    (hf : ∀ x, f x ≤ l.count x) :
    ∃ s, List.Sublist s l ∧ ∀ x, s.count x = f x := by
  induction l generalizing f with
  | nil => exact ⟨[], .slnil, fun x => (hf x).antisymm' (Nat.zero_le _)⟩
  | cons a l ih =>
    by_cases ha : f a = 0
    · have he (x : α) : f x ≤ l.count x := by
        by_cases hx : x = a
        · rw [hx, ha]
          exact Nat.zero_le _
        simpa only [List.count_cons, beq_iff_eq, ite_eq_right (Ne.symm hx),
          add_zero] using hf x
      obtain ⟨s,hs,hc⟩ := ih f he
      exact ⟨s,hs.cons a,hc⟩
    let g (x : α) := f x - if a = x then 1 else 0
    have he (x : α) : g x ≤ l.count x := by
      have hh := hf x
      simp only [List.count_cons, beq_iff_eq] at hh
      unfold g
      omega
    obtain ⟨s,hs,hc⟩ := ih g he
    refine ⟨a::s,hs.cons_cons a,fun x => ?_⟩
    simp only [List.count_cons, beq_iff_eq, hc, g]
    split
    · rename_i h
      subst x
      omega
    omega

variable [NeZero q] {hq : q.Coprime 5} {d : ZMod 5} {l : List ℕ}

private theorem length (xs : Slots q) : ∑ x, xs.count x = xs.length := by
  induction xs with
  | nil => simp
  | cons a l ih => simp [List.count_cons, sum_add_distrib, ih]

theorem realize (hq : q.Coprime 5) (hu : Complete u) (ha : Listed u xs)
    (hp : Profile (reduce q ∘ u)) (hd : d ≠ 0) :
    ∃ l ∈ triples (xs.map ZMod.val), Realizes hq u d l := by
  obtain ⟨s,hs,hc⟩ := choose (0::xs) (pick hq u d) (capacity hq hu ha d)
  have hl : s.length = 3 := by
    rw [← length, sum_congr rfl (fun i _ => hc i)]
    exact three hq hp hd
  refine ⟨_,?_,s,rfl,hc⟩
  rw [triples, List.mem_dedup, List.mem_sublistsLen, List.length_map]
  exact ⟨by simpa only [List.map_cons, ZMod.val_zero] using hs.map ZMod.val,hl⟩

theorem Realizes.sum {M : Type} [AddCommMonoid M] (h : Realizes hq u d l) (f : ℕ → M) :
    (l.map f).sum = ∑ x, pick hq u d x • f x.val := by
  obtain ⟨s,rfl,hs⟩ := h
  simp only [← hs]
  clear hs
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih]
    simp [List.count_cons, add_smul, sum_add_distrib, ite_smul, add_comm]

end Parity

end ConductorDescent.Census24.OddLabels
