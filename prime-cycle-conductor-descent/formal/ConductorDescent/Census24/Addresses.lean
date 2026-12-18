module

public import ConductorDescent.Census24.Orientation

/-!
# Mixed-radix addresses for independent choices

A contiguous block has as many addresses as the product of
the list lengths. Every compatible tuple has such an address,
even without assuming the lists have no repetitions.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Number of addresses of a block of length n starting at j. -/
@[expose]
def extent (L : ℕ → List ℕ) (j : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.mul (L j).length (extent L (j+1) n)

/-- Read one member of a tuple with address i. -/
@[expose]
def pick (L : ℕ → List ℕ) (j i : ℕ) : Frame
  | 0 => (L j).getD (Nat.mod i (L j).length) 0
  | n+1 => pick L (j+1) (Nat.div i (L j).length) n

theorem join_address {i a j b : ℕ} (hi : i < a) (hj : j < b) :
    ∃ k < a*b, k % a = i ∧ k / a = j := by
  have ha : 0 < a := by omega
  refine ⟨i + a*j, ?_, ?_, ?_⟩
  · have ht := Nat.mul_le_mul_left a hj
    rw [Nat.mul_succ] at ht
    omega
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  rw [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt hi, Nat.zero_add]

theorem address {L : ℕ → List ℕ} {f : Frame} {j n : ℕ}
    (h : ∀ u < n, f (j+u) ∈ L (j+u)) :
    ∃ i < extent L j n, ∀ u < n, pick L j i u = f (j+u) := by
  induction n generalizing j with
  | zero => exact ⟨0, by simp [extent], fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    have h0 : f j ∈ L j := h 0 (by omega)
    obtain ⟨x,hx,he⟩ := List.mem_iff_getElem.mp h0
    obtain ⟨y,hy,ht⟩ := ih (j := j+1) (fun u hu => by
      rw [show j+1+u = j+(u+1) by omega]
      exact h _ (by omega))
    obtain ⟨i,hi,hm,hd⟩ := join_address hx hy
    refine ⟨i,hi,?_⟩
    intro u hu
    cases u with
    | zero =>
      change (L j).getD (i % (L j).length) 0 = f j
      rw [hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, ← he]
      rfl
    | succ u =>
      change pick L (j+1) (i / (L j).length) u = _
      rw [hd, ht u (by omega), show j+1+u = j+(u+1) by omega]

end ConductorDescent.Census24
