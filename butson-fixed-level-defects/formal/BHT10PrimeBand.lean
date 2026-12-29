module

public import BHT10PrimeLine
public import BHT10PrimeMinus

public section

/- Undo inversion for the bottom row only. Both actual column bits enter
   with the same sign when the two row bits coincide. -/
noncomputable section
open scoped ComplexConjugate

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

/-- Use ordinary column order above and inversion fixing zero below. -/
@[expose] def key (s : Bool) (j : ZMod p) : ZMod p := if s then j⁻¹ else j

theorem key_twice (s : Bool) (j : ZMod p) : key s (key s j) = j := by
  cases s <;> simp [key]

/-- The self-inverse permutation of residues selected by the row block. -/
@[expose] def twist (s : Bool) : ZMod p ≃ ZMod p where
  toFun := key s
  invFun := key s
  left_inv := key_twice s
  right_inv := key_twice s

/-- Add the two column blocks after the row block's Fourier reindexing. -/
@[expose] def sums (X : Grid p) (s : Bool) : Sheet p :=
  fun a j => X (s,a) (false,key s j) + X (s,a) (true,key s j)

theorem row_band (X : Grid p) (s : Bool) (a b : ZMod p) :
    row X (s,a) (s,b) =
      wave (sums X s a) (a-b) - wave (sums X s b) (a-b) := by
  rw [row_split, ← Equiv.sum_comp (twist (p := p) s) (fun j =>
      summand X (s,a) (s,b) (false,j) + summand X (s,a) (s,b) (true,j))]
  simp only [wave, ft, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have e : mark (j * (a-b)) = mark (a*j) * conj (mark (b*j)) := by
    rw [show j * (a-b) = a*j + -(b*j) by ring, mark_add, mark_conj]
  rw [e]
  cases s <;> simp [summand, seed, sums, twist, key, map_neg] <;> ring

theorem tangent_split (X : Grid p) :
    tangent X ↔ (∀ s, strip (sums X s)) ∧ differences X ∈ cross p := by
  constructor
  · intro h
    constructor
    · intro s
      apply (modes_strip _).mp
      intro a b hab
      apply sub_eq_zero.mp
      rw [← row_band]
      exact h (s,a) (s,b) (fun e => hab (congrArg Prod.snd e))
    · exact (all_mixed X).mp (fun i k e => h i k (fun t => e (congrArg Prod.fst t)))
  · rintro ⟨hs, hd⟩ i k hik
    by_cases e : i.1 = k.1
    · rcases i with ⟨s,a⟩
      rcases k with ⟨t,b⟩
      change s = t at e
      subst t
      have hab : a ≠ b := fun f => hik (congrArg (fun j => (s,j)) f)
      rw [row_band]
      exact sub_eq_zero.mpr ((modes_strip _).mpr (hs s) a b hab)
    · exact (all_mixed X).mpr hd i k e

end BHT10.Fourier
