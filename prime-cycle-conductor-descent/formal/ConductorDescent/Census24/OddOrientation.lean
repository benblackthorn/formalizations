module

public import ConductorDescent.Census24.OddIndices
import ConductorDescent.Census24.OddAdjoint

/-!
# Removing independent sign choices and exchange

Compare the row weight with that of the negated row. After
choosing signs independently, put the lighter row first.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {p : List ℕ} {xs ys : Slots q}

/-- Negate the sign attached to one magnitude. -/
@[expose]
def opposite (i : ℕ) := if i = 0 then 0 else if i%2 = 1 then i+1 else i-1

/-- A weight for comparing unordered lists of indices. -/
@[expose]
def tag (l : List ℕ) := (l.map fun i => 2^(3*i)).sum

/-- Choose one of the two orientations of a row. -/
@[expose]
def preferred (l : List ℕ) := Nat.ble (tag l) (tag (l.map opposite))

/-- Sorted signed indices of the given row. -/
@[expose]
def row (p : List ℕ) (xs : Slots q) := arrange (xs.map (code p))

theorem On.left (h : On p xs ys) : On p (xs.map Neg.neg) ys := by
  intro n
  rw [h]
  simp only [support, List.map_append, List.map_map, Function.comp_def, mag_neg]

private theorem tag_eq {l k : List ℕ} (h : l.Perm k) : tag l = tag k :=
  (h.map (fun i => 2^(3*i))).sum_eq

variable [Fact q.Prime]

private theorem code_neg (hn : 2 < q) (p : List ℕ) (a : ZMod q) :
    code p (-a) = opposite (code p a) := by
  by_cases h : a = 0
  · simp [h,code,opposite]
  have hh : a.val ≠ (-a).val := fun he => distinct_opposites hn h (ZMod.val_injective _ he)
  simp only [code, mag_neg, ite_eq_right h, ite_eq_right (neg_ne_zero.mpr h)]
  rcases mag_choice a with he|he
  · simp only [he, ite_eq_right (Ne.symm hh), ite_true, opposite]
    split_ifs <;> omega
  simp only [he, ite_eq_right hh, ite_true, opposite]
  split_ifs <;> omega

private theorem preferred_iff (hn : 2 < q) :
    preferred (row p xs) = true ↔ tag (row p xs) ≤ tag (row p (xs.map Neg.neg)) := by
  have he : tag ((row p xs).map opposite) = tag (row p (xs.map Neg.neg)) := by
    rw [row, row, tag_eq ((arrange_perm _).map _), tag_eq (arrange_perm _)]
    simp only [List.map_map, Function.comp_def, code_neg hn]
  rw [preferred, Nat.ble_eq, he]

private theorem prefer (hq : q.Coprime 5) (hn : 2 < q) (ht : Trial xs ys) (hp : On p xs ys) :
    ∃ zs, Trial zs ys ∧ On p zs ys ∧ preferred (row p zs) = true := by
  rcases le_total (tag (row p xs)) (tag (row p (xs.map Neg.neg))) with h|h
  · exact ⟨xs,ht,hp,(preferred_iff hn).mpr h⟩
  refine ⟨xs.map Neg.neg,ht.left hq,hp.left,(preferred_iff hn).mpr ?_⟩
  simpa [Function.comp_def] using h

theorem oriented (hq : q.Coprime 5) (hn : 2 < q) (hu : Uses q p) :
    ∃ xs ys : Slots q, Trial xs ys ∧ On p xs ys ∧ preferred (row p xs) = true ∧
      preferred (row p ys) = true ∧ tag (row p xs) ≤ tag (row p ys) := by
  obtain ⟨xs,ys,ht,hp⟩ := hu
  obtain ⟨x,ha,hb,hx⟩ := prefer hq hn ht hp
  obtain ⟨y,hc,hd,hy⟩ := prefer hq hn ha.swap hb.swap
  rcases le_total (tag (row p x)) (tag (row p y)) with h|h
  · exact ⟨x,y,hc.swap,hd.swap,hx,hy,h⟩
  exact ⟨y,x,hc,hd,hy,hx,h⟩

end ConductorDescent.Census24.OddLabels
