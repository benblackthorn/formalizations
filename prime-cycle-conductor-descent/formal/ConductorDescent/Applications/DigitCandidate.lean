module

public import ConductorDescent.Applications.DigitFill

/-!
# Coverage of the surviving candidates

A free column reads the next entry of a proposed word.
Enumerating all words of sufficient length covers every
possible solution of the affine system.
-/

public section

namespace ConductorDescent.DigitCheck

/-- Choose the appropriate entries of an assignment to d free coordinates. -/
@[expose]
def prescribe (w d : ℕ) (P : ℕ → Lanes) (c j : ℕ) : Lanes :=
  total (fun i => retain (tally w P j i) (uniform w (coeff 1 0 c (cube 1 d i)))) d

/-- Combine the recovered unknowns and the prescribed tail. -/
@[expose]
def candidate (w q k d : ℕ) (A P : ℕ → Lanes) (c i : ℕ) : Lanes :=
  if i < k then fill (w * q) k P (prescribe (w * q) d P c) k i else A (i - k)

variable {w p k e m d q o : ℕ} {A P M : ℕ → Lanes} {y : Word}

private theorem prescribed (hp : p < w) (hf : free w p P k ≤ d) (x : Word) :
    ∃ c < 5 ^ d, Agrees w p k P (prescribe w d P c) x := by
  obtain ⟨u, hu⟩ := assign w p k P x
  obtain ⟨c, hc, he⟩ := cube_covers (show 0 < 1 by decide) d u
  refine ⟨c, hc, fun j hj hz => ?_⟩
  have ht : free w p P j < d := lt_of_lt_of_le (free_lt hj hz) hf
  rw [prescribe, at_total, Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr ht)]
  · rw [at_retain, ite_eq_left ((tally_bit hp).mpr rfl), at_uniform hp,
      he, ite_eq_left ht, hu j hj hz]
  intro i _ hi
  rw [at_retain, ite_eq_right (mt (tally_bit hp).mp hi.symm)]

theorem TailAt.candidate (h : TailAt w p o k e A y) (hp : p < w) (ho : o < q)
    (hs : Satisfies (w * q) (o * w + p) (k + 1) m M (augment k y))
    (hf : free (w * q) (o * w + p) (pivot (w * q) (k + 1) m M) k ≤ d) :
    ∃ c < 5 ^ d, ∀ i < k + e,
      (DigitCheck.candidate w q k d A (pivot (w * q) (k + 1) m M) c i).atBit (o * w + p)
        = y i := by
  have hb := field_bound hp ho
  obtain ⟨c, hc, hu⟩ := prescribed hb hf (augment k y)
  refine ⟨c, hc, fun i hi => ?_⟩
  rw [DigitCheck.candidate]
  split
  · rename_i hl
    rw [hs.fill hb (last_augment _ _) hu i hl.le, augment, ite_eq_right hl.ne]
  rename_i hl
  rw [← coeff, h (i - k) (by omega), Nat.add_sub_of_le (le_of_not_gt hl)]

end ConductorDescent.DigitCheck
