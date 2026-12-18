module

public import ConductorDescent.Applications.PentagonSample

/-!
# Reading the two halves as successive intervals

Number the residues in increasing order. Opposite columns
have opposite character values, so their counts contribute
through their difference.
-/

public section

namespace ConductorDescent.Pentagon.Grid

variable {M : Type} [AddCommMonoid M]

theorem segments (f : ℕ → M) (m n : ℕ) :
    ∑ i ∈ Finset.range (m*n), f i =
      ∑ j ∈ Finset.range m, ∑ d ∈ Finset.range n, f (j*n+d) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem cyclic_sum {n : ℕ} [NeZero n] (f : ZMod n → M) :
    ∑ i, f i = ∑ i ∈ Finset.range n, f i := by
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun i _ => Finset.mem_range.mpr (ZMod.val_lt i)
  · exact fun _ _ _ _ h => ZMod.val_injective n h
  · exact fun j hj => ⟨↑j, Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩
  intro i _
  rw [ZMod.natCast_zmod_val]

variable {p q k : ℕ}

/-- Read a coefficient with or without inversion. -/
@[expose]
def atCell (u : Probe p q (2*k)) (rev : Bool) (j d : ℕ) :=
  if rev then u.weight (-↑j) (-↑d) else u.weight j d

private theorem second (u : Probe p q (2*k)) (ho : u.time k = -1)
    (rev : Bool) (j d : ℕ) : atCell u rev (k+j) d = -atCell u rev j d := by
  have hn : -(k : ZMod (2*k)) = k := by
    apply neg_eq_of_add_eq_zero_left
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  cases rev
  · simp [atCell, Probe.weight, u.time_add, ho]
  simp [atCell, Probe.weight, hn, u.time_add, ho]

theorem line_arrays [NeZero k] [NeZero q] (u : Probe p q (2*k)) (ho : u.time k = -1)
    (F : Frame q (2*k)) (rev : Bool) :
    u.line rev F = ∑ j ∈ Finset.range k, ∑ d ∈ Finset.range (5*q),
      ((F j d : ZMod p) - (F (j+k) d : ZMod p)) * atCell u rev j d := by
  rw [Probe.line, cyclic_sum]
  have he : 2*k = k+k := two_mul _
  rw [show Finset.range (2*k) = Finset.range (k+k) from congrArg Finset.range he,
    Finset.sum_range_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cyclic_sum, cyclic_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (F j d : ZMod p) * atCell u rev j d +
    (F (↑(k+j) : ZMod (2*k)) d : ZMod p) * atCell u rev (k+j) d = _
  rw [second u ho, Nat.cast_add, add_comm (↑k : ZMod (2*k)), mul_neg, sub_mul, sub_eq_add_neg]

end ConductorDescent.Pentagon.Grid
