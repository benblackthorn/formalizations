module

public import ConductorDescent.Census24.OddMagnitude
public import ConductorDescent.Census24.OddAction
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Field.ZMod

/-!
# Normalizing a nonzero label to one

The remaining magnitudes form a strictly increasing list of
length at most three in the interval from two to half the
multiplier.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- Increasing lists of up to n entries in a closed interval. -/
@[expose]
def increasing : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n+1, a, b => [] :: (List.range' a (b+1-a)).flatMap fun i =>
      (increasing n (i+1) b).map (i :: ·)

/-- Possible nonzero magnitudes after scaling. -/
@[expose]
def palettes (q : ℕ) := (increasing 3 2 (q/2)).map (1 :: ·)

/-- A trial whose magnitudes are precisely the entries of the list. -/
@[expose]
def Uses (q : ℕ) (p : List ℕ) : Prop :=
  ∃ xs ys : Slots q, Trial xs ys ∧ ∀ a, a ∈ p ↔ a ∈ support (xs ++ ys)

private theorem mem_increasing {l : List ℕ} {n a b : ℕ} (hl : l.length ≤ n)
    (hs : l.Pairwise (· < ·)) (hr : ∀ x ∈ l, a ≤ x ∧ x ≤ b) :
    l ∈ increasing n a b := by
  induction n generalizing l a with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)]
    simp [increasing]
  | succ n ih =>
    cases l with
    | nil => simp [increasing]
    | cons x xs =>
      obtain ⟨ht,hu⟩ := List.pairwise_cons.mp hs
      obtain ⟨hx,hb⟩ := hr x (by simp)
      rw [increasing]
      refine List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨x,?_,List.mem_map.mpr ⟨xs,?_,rfl⟩⟩)
      · rw [List.mem_range'_1]
        omega
      apply ih (by simpa using hl) hu
      exact fun i hi => ⟨ht i hi,(hr i (List.mem_cons_of_mem _ hi)).2⟩

variable {q : ℕ} [Fact q.Prime] {xs ys : Slots q}

private theorem normalized (hn : 2 < q) (h : Trial xs ys) (hm : 1 ∈ xs ++ ys) :
    ∃ p ∈ palettes q, Uses q p := by
  let s := support (xs ++ ys)
  have : Fact (1 < q) := ⟨by omega⟩
  have he : mag (1 : ZMod q) = 1 :=
    (min_le_left _ _ |>.trans_eq (ZMod.val_one q)).antisymm (mag_pos one_ne_zero)
  have ht : 1 ∈ s := mem_support.mpr ⟨by decide,1,hm,he⟩
  let t := s.erase 1
  have hl : t.card ≤ 3 := by
    have hh : s.card ≤ 4 := h.bound hn
    rw [card_erase_of_mem ht]
    omega
  have hr (n : ℕ) (hn : n ∈ t.sort) : 2 ≤ n ∧ n ≤ q/2 := by
    obtain ⟨ha,hb⟩ := mem_erase.mp ((mem_sort _).mp hn)
    obtain ⟨hc,x,_,rfl⟩ := mem_support.mp hb
    exact ⟨by omega,mag_bound x⟩
  refine ⟨1::t.sort,List.mem_map.mpr ⟨_,mem_increasing (by rwa [length_sort])
    t.sortedLT_sort.pairwise hr,rfl⟩,xs,ys,h,fun a => ?_⟩
  rw [List.mem_cons, mem_sort, mem_erase]
  change a = 1 ∨ a ≠ 1 ∧ a ∈ s ↔ a ∈ s
  by_cases h₁ : a = 1 <;> simp [h₁,ht]

theorem pure_of_palettes (hq : q.Coprime 5) (hn : 2 < q)
    (h : ∀ p ∈ palettes q, ¬Uses q p) : PureAt q := by
  refine pure_of_absent hq fun xs ys hxy => ?_
  obtain ⟨x,hx,hne⟩ := hxy.active
  obtain ⟨p,hp,hu⟩ := normalized hn (hxy.scale hq (inv_ne_zero hne)) (by
    rw [← List.map_append, ← inv_mul_cancel₀ hne]
    exact List.mem_map_of_mem hx)
  exact h p hp hu

end ConductorDescent.Census24.OddLabels
