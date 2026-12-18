module

public import ConductorDescent.Census24.PositiveLoads
public import ConductorDescent.Census24.PositiveCodec

/-!
# Recovering a mask from assigned slots

A selected half gives a twelve-bit integer. The checks on the
number of selected positions and on slot zero put this integer
in the fixed list of 462 choices.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

open Binary

/-- Equal consecutive letters are assigned in nondecreasing order. -/
@[expose]
def Sorted (l : List ℕ) (a : ℕ) : Prop :=
  ∀ i < 11, l.getD i 0 = l.getD (i+1) 0 → pick a i = true → pick a (i+1) = true

variable {xs : List Slot} {a x j : ℕ}

theorem chosen (h : xs.length = 12) (hn : xs.countP Prod.snd = 6)
    (hs : (xs.getD 0 (0,false)).2 = false) :
    ∃ a < 462, ∀ i < 12, pick a i = (xs.getD i (0,false)).2 := by
  let f (i : ℕ) := if (xs.getD i (0,false)).2 then 1 else 0
  let w := pack 1 f 12
  have hf (i : ℕ) (_ : i < 12) : f i < 2^1 := by unfold f; split <;> decide
  have hw (i : ℕ) (hi : i < 12) : w.testBit i = (xs.getD i (0,false)).2 := by
    unfold w
    rw [test_pack (by decide) hf (by omega),
      Nat.div_one, Nat.mod_one]
    unfold f
    cases (xs.getD i (0,false)).2 <;> decide
  have hc : (List.range 12).countP w.testBit = 6 := by
    rw [← hn]
    have hh := congrArg (List.countP Prod.snd) (getD_range h (0,false))
    rw [List.countP_map] at hh
    refine Eq.trans (List.countP_congr ?_) hh
    intro i hi
    rw [hw i (List.mem_range.mp hi)]
    rfl
  have hm : w ∈ masks := by
    rw [masks_eq, choices, List.mem_filter]
    refine ⟨List.mem_range.mpr (pack_lt (by decide) hf), ?_⟩
    rw [hw 0 (by decide), hs, hc]
    decide
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i, by rwa [← masks_length], fun k hk => ?_⟩
  simpa only [pick, List.getD, List.getElem?_eq_getElem hi, he,
    Option.getD_some] using hw k hk

private theorem digit_at (h : xs.length = 12) (h₁ : xs.map Prod.fst = letters x j)
    (i : ℕ) (hi : i < 12) :
    letter x j i = (xs.getD i (0,false)).1 := by
  have ht : i < xs.length := h.symm ▸ hi
  simp only [letter, ← h₁, List.getD, List.getElem?_map, List.getElem?_eq_getElem ht]
  rfl

theorem chosen_sorted (h : xs.length = 12) (h₁ : xs.map Prod.fst = letters x j)
    (hp : xs.Pairwise ordered) (hc : ∀ i < 12, pick a i = (xs.getD i (0,false)).2) :
    Sorted (letters x j) a := by
  intro i hi he
  have ha : i < xs.length := by omega
  have hb : i+1 < xs.length := by omega
  have hs := List.pairwise_iff_getElem.mp hp i (i+1) ha hb (by omega)
  rw [hc _ (by omega), hc _ (by omega)]
  change letter x j i = letter x j (i+1) at he
  rw [digit_at h h₁ _ (by omega), digit_at h h₁ _ (by omega)] at he
  simp only [List.getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    Option.getD_some] at he ⊢
  exact hs he

theorem chosen_part (h : xs.length = 12) (h₁ : xs.map Prod.fst = letters x j)
    (hc : ∀ i < 12, pick a i = (xs.getD i (0,false)).2)
    (b : Bool) (d : Digit 5) :
    part x j a b d = xs.countP (fun p => p.1 == d.val && p.2 == b) := by
  have hh := congrArg (List.countP (fun p : Slot => p.1 == d.val && p.2 == b))
    (getD_range h (0,false))
  rw [List.countP_map] at hh
  refine Eq.trans (List.countP_congr ?_) hh
  intro i hi
  rw [hc _ (List.mem_range.mp hi), digit_at h h₁ _ (List.mem_range.mp hi)]
  rfl

end ConductorDescent.Pentagon.Positive
