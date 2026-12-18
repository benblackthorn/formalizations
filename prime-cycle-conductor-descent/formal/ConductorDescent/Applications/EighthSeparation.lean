module

public import ConductorDescent.Applications.EighthSums
public import ConductorDescent.Applications.QuarterValues

/-!
# Separate two four-column sums

An arbitrary predicate on the residues suffices. Verify it
on every sum for the first group and its negation on each
complement for the second group. The predicate may accept
extra values as long as these tests succeed.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter

/-- Evaluate a predicate at every possible sum. -/
@[expose]
noncomputable def every : List ℕ → (ℕ → Bool) → Bool
  | [], p => p 0
  | i :: is, p => (pool i).all fun u => every is (fun w => p ((u+w)%2^40))

theorem test {is : List ℕ} {v : Value} {p : ℕ → Bool} (h : Attains is v)
    (he : every is p = true) : p v.val = true := by
  induction is generalizing v p with
  | nil =>
    rw [Attains] at h
    rw [h, ZMod.val_zero]
    exact he
  | cons i is ih =>
    obtain ⟨u,hu,w,hw,rfl⟩ := h
    rw [every] at he
    have hp := ih hw (List.all_eq_true.mp he u hu)
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val] at hp
    exact hp

/-- Positive on the first sums, negative on the complements of the second. -/
@[expose]
noncomputable def separates (p : ℕ → Bool) (s : List ℕ × List ℕ) :=
  every s.1 p && every s.2 (fun w => !(p (counter target w)))

theorem exclude {s : List ℕ × List ℕ} {p : ℕ → Bool} (h : separates p s = true) :
    ¬ Attains (s.1 ++ s.2) (target : Value) := by
  intro ha
  obtain ⟨x,y,hx,hy,he⟩ := ha.split
  rw [separates, Bool.and_eq_true] at h
  have hp := test hx h.1
  have hn := test hy h.2
  rw [counter_eq, sub_eq_iff_eq_add.mpr he, hp] at hn
  contradiction

end ConductorDescent.Pentagon.Eighth
