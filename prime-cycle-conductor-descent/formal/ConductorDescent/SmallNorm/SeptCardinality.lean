module

public import ConductorDescent.SmallNorm.SeptSingles
public import ConductorDescent.SmallNorm.SeptOuterGraph

/-!
# Counting seven translates

Each translate must have an edge. Count a solitary edge twice,
so that each translate has weight at least two. A row with at
most three classes has weight at most six. A row with four
classes uses at most five edges in total and at most the
permitted number of solitary edges.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven

open Finset

variable {s : Verdict} {k m p v : ℕ} {q : ℂ} {H : ℕ → ℂ} {l r : Fin 7 → ℕ}

/-- An edge is solitary when the two rows together have just this one. -/
@[expose]
def solitary (l r : Fin 7 → ℕ) (i : Fin 7) : Finset (Fin 6) :=
  if (support (l i)).card = 1 ∧ (support (r i)).card = 0 then support (l i) else ∅

/-- Weight of a row, with solitary edges counted twice. -/
@[expose]
def weight (l r : Fin 7 → ℕ) :=
  ∑ i, ((support (l i)).card + (solitary l r i).card)

theorem weight_lower (has : ∀ i, (support (l i)).card = 0 → (support (r i)).card ≠ 0) :
    14 ≤ weight l r + weight r l := by
  have low (i : Fin 7) :
      2 ≤ (support (l i)).card + (solitary l r i).card +
        ((support (r i)).card + (solitary r l i).card) := by
    have := has i
    unfold solitary
    split_ifs <;> omega
  rw [weight, weight, ← sum_add_distrib]
  exact (show 14 = ∑ _ : Fin 7, 2 by decide) ▸ sum_le_sum (fun i _ => low i)

private theorem weight_eq (dis : ∀ i j, i ≠ j → Disjoint (support (l i)) (support (l j))) :
    weight l r = (univ.biUnion fun i => support (l i)).card +
      (univ.biUnion (solitary l r)).card := by
  have a : (↑(univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint (fun i => support (l i)) :=
    fun i _ j _ ne => dis i j ne
  have b : (↑(univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint (solitary l r) := by
    intro i _ j _ ne
    change Disjoint (solitary l r i) (solitary l r j)
    unfold solitary
    split_ifs <;> first | exact dis i j ne | simp
  rw [weight, sum_add_distrib, card_biUnion a, card_biUnion b]

private theorem solitary_sub (l r : Fin 7 → ℕ) :
    univ.biUnion (solitary l r) ⊆ univ.biUnion fun i => support (l i) := by
  intro a ha
  obtain ⟨i, hi, h⟩ := mem_biUnion.mp ha
  refine mem_biUnion.mpr ⟨i, hi, ?_⟩
  unfold solitary at h
  split at h
  · exact h
  simp at h

private theorem solitary_hits (bs : Bases k m H)
    (ls : ∀ i, Route m H (translate q i) (l i))
    (alone : ∀ i, (support (r i)).card = 0 → cross (gather p (l i)) = v) :
    univ.biUnion (solitary l r) ⊆ hits p v := by
  intro a ha
  obtain ⟨i, _, h⟩ := mem_biUnion.mp ha
  unfold solitary at h
  split at h
  · next ok => exact hits_of_single ((ls i).found bs) ok.1 (alone i ok.2) h
  simp at h

theorem weight_upper (bs : Bases k m H) (hq : q ∈ roots k) (far : q ^ 21 ≠ 1)
    (ls : ∀ i, Route m H (translate q i) (l i)) (ne : v ≠ blank)
    (test : m = 4 → singleTest s p = true)
    (alone : ∀ i, (support (r i)).card = 0 → cross (gather p (l i)) = v) :
    weight l r ≤ 5 + allowance s (principal (loops p)) v := by
  rw [weight_eq (disjoint_translates bs hq far ls)]
  by_cases full : m = 4
  · exact Nat.add_le_add (five_edges (missing_outer bs hq far ls))
      ((card_le_card (solitary_hits bs ls alone)).trans (hits_bound (test full) ne))
  have bound (x : Fin 6) (hx : x ∈ univ.biUnion fun i => support (l i)) : edge x / 4 < m := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hx
    exact ((ls i).connection hi).1
  have := (edge_bound _ bound).2 (by have := bs.bound; omega)
  have := card_le_card (solitary_sub l r)
  have := one_allowed s (principal (loops p)) v
  omega

end ConductorDescent.SmallNorm.Time.Ten.Fibre.Seven
