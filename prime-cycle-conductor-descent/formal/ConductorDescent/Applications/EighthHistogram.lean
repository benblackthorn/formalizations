module

public import ConductorDescent.Applications.EighthLists
import ConductorDescent.Applications.QuarterBuild

/-!
# Encoding a quarter column directly from its slots

A slot of digit d contributes one unit in the d-th base-eight
place. This expression requires only twelve slots even when
the column has many distinct digit labels.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Binary

/-- Histogram of the selected slots of a parity column. -/
@[expose]
noncomputable def histogram (x j a : ℕ) (b : Bool) :=
  Grid.total (fun i => if Positive.pick a i = b then 2^(Positive.letter x j i*3) else 0) 12

private theorem packed (f : ℕ → ℕ) (n : ℕ) :
    pack 3 f n = ∑ i ∈ Finset.range n, 2^(i*3)*f i := by
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack, ih, Finset.sum_range_succ]

private theorem counted (p : ℕ → Bool) (n : ℕ) :
    (List.range n).countP p = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, Finset.sum_range_succ]
    cases he : p n <;> simp [he]

theorem encode_part (x j a : ℕ) (b : Bool) :
    encode (Positive.part x j a b) = histogram x j a b := by
  rw [encode, packed, histogram, Grid.total_eq]
  simp_rw [Positive.part, counted, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : Positive.letter x j i < 25 := by
    rw [← Quarter.letter_val]
    exact ZMod.val_lt _
  rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr h)]
  · simp [ZMod.val_natCast_of_lt h]
  intro d hd he
  have hv : d < 5*5 := Finset.mem_range.mp hd
  simp [ZMod.val_natCast_of_lt hv, Ne.symm he]

end ConductorDescent.Pentagon.Eighth
