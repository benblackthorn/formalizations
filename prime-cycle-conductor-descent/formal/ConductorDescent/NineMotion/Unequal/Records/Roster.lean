module

public import ConductorDescent.NineMotion.Unequal.Records.Order

/-!
# Combining the surviving prefixes

Concatenate only the initial portions of the seven pages. Each
surviving pair of masks on any page appears in the shorter list.
Distinct hole indices allow the page counts to be added directly.
-/

public section

namespace ConductorDescent.NineMotion.Unequal

open Triples Finset
open Twin renaming Triple → Record

/-- A bank and the number of initial rows retained from it. -/
abbrev Pages := List (Bank × ℕ)

/-- The total number of retained positions. -/
@[expose]
def length : Pages → ℕ
  | [] => 0
  | (_, k) :: ps => k + length ps

/-- Stack the prefixes in one column, from low to high. -/
@[expose]
def stack (a j : ℕ) : Pages → ℕ
  | [] => 0
  | (P,k) :: ps => (field P a j &&& (2 ^ k - 1)) ||| (stack a j ps <<< k)

/-- One membership field in the list of survivors. -/
@[expose]
def column (ps : Pages) (a j : ℕ) := OddCatalog.small (fun t => stack a t ps) j

/-- The pair of masks in one position. -/
@[expose]
def result (ps : Pages) (i : ℕ) := (read (column ps 29) i, read (column ps 0) i)

/-- A pair is represented by one of the retained positions. -/
@[expose]
def Listed (ps : Pages) (x : Part × Part) := ∃ j < length ps, result ps j = x

/-- A family in the given interval, with its survivors represented. -/
@[expose]
def Covered (ps : Pages) (l h n : ℕ) : Prop :=
  ∃ F : Finset Record, F.card = n ∧ ∀ x ∈ F, Valid x ∧ l ≤ index x.1 ∧ index x.1 ≤ h ∧
    (mass x.2.1 x.2.2 ≤ limit x.2.2 → Listed ps x.2)

variable {ps : Pages} {i n m k l r h : ℕ} {P : Bank}

private theorem first (ps : Pages) (a : ℕ) (hi : i < k) :
    read (column ((P,k)::ps) a) i = read (field P a) i := by
  ext x
  rw [mem_read, mem_read, column, OddCatalog.small_eq, stack, Nat.testBit_or,
    Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.and_true,
    Nat.testBit_shiftLeft, decide_eq_false (Nat.not_le.mpr hi), Bool.false_and, Bool.or_false]

private theorem later (ps : Pages) (a i : ℕ) :
    read (column ((P,k)::ps) a) (k+i) = read (column ps a) i := by
  ext x
  rw [mem_read, mem_read, column, column, OddCatalog.small_eq, OddCatalog.small_eq, stack,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    decide_eq_false (by omega : ¬ k+i < k), Bool.and_false, Bool.false_or, Nat.testBit_shiftLeft,
    decide_eq_true (by omega : k+i ≥ k), Bool.true_and, Nat.add_sub_cancel_left]

private theorem listed (hp : (P,k) ∈ ps) (hi : i < k) : Listed ps (record P i).2 := by
  induction ps with
  | nil => exact (List.not_mem_nil hp).elim
  | cons x ps ih =>
    obtain ⟨Q, m⟩ := x
    rcases List.mem_cons.mp hp with he | he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨i, by rw [length]; omega, ?_⟩
      rw [result, first ps 29 hi, first ps 0 hi]
      rfl
    obtain ⟨j, hj, hj'⟩ := ih he
    refine ⟨m+j, by rw [length]; omega, ?_⟩
    rw [result, later, later]
    exact hj'

theorem covered_page (ht : checked P n k l h = true) (hp : (P,k) ∈ ps) :
    Covered ps l h n := by
  have hv := verify ht
  refine ⟨(range n).image (record P), ?_, ?_⟩
  · rw [card_image_of_injOn hv.distinct, card_range]
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  rw [mem_range] at hi
  obtain ⟨h₁,h₂⟩ := hv.bounds hi
  exact ⟨hv.valid hi, h₁, h₂, fun hs => listed hp (hv.short hi hs)⟩

theorem Covered.merge (ha : Covered ps l r n) (hb : Covered ps (r+1) h m)
    (h₁ : l ≤ r) (h₂ : r ≤ h) :
    Covered ps l h (n+m) := by
  obtain ⟨A, ca, va⟩ := ha
  obtain ⟨B, cb, vb⟩ := hb
  have hd : Disjoint A B := disjoint_left.mpr fun x ax bx =>
    Nat.not_lt_of_ge (va x ax).2.2.1 (vb x bx).2.1
  refine ⟨A ∪ B, by rw [card_union_of_disjoint hd, ca, cb], ?_⟩
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨hv, hl, hr, hs⟩ := va x hx
    exact ⟨hv, hl, by omega, hs⟩
  obtain ⟨hv, hr, hh, hs⟩ := vb x hx
  exact ⟨hv, by omega, hh, hs⟩

theorem Covered.complete (hc : Covered ps l h 836543) {x : Record} (hv : Valid x)
    (hs : mass x.2.1 x.2.2 ≤ limit x.2.2) : Listed ps x.2 := by
  obtain ⟨F, hf, hg⟩ := hc
  exact (hg x (family_full (fun y hy => (hg y hy).1) hf hv)).2.2.2 hs

end ConductorDescent.NineMotion.Unequal
