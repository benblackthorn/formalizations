module

public import ConductorDescent.Applications.PentagonCells
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# The integer products are the character scores

Read the linear forms from the numeric record and move the
result into the prime field. The opposite score in one row
agrees exactly with the forward score in the other.
-/

public section

namespace ConductorDescent.Pentagon.Grid

namespace Stage

variable {s : Stage} {x y : ℕ} {F G : Frame s.q (2*s.k)}

theorem linear_lt (b : s.Basis) (x h : ℕ) (rev : Bool) : s.linear x h rev < s.p :=
  Nat.mod_lt _ b.ppos

private theorem linear_eq (b : s.Basis) (x : ℕ) (h : Fin 4) (rev : Bool) :
    (s.linear x h.val rev : ZMod s.p) =
      ∑ j ∈ Finset.range s.k, ∑ d ∈ Finset.range s.alphabet,
        (s.count x j d : ZMod s.p) * atCell (b.probe h) rev j d := by
  rw [linear, ZMod.natCast_mod, total_eq, cells, segments, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Nat.cast_mul, ← b.coefficient_eq h rev (Finset.mem_range.mp hj) (Finset.mem_range.mp hd)]
  rfl

theorem Represents.factor_eq [NeZero s.q] [NeZero s.k] (hx : s.Represents x F) (b : s.Basis)
    (h : Fin 4) (rev : Bool) :
    (s.factor x h.val rev : ZMod s.p) = (b.probe h).line rev F := by
  rw [factor, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub (linear_lt b _ _ _).le,
    ZMod.natCast_self, zero_sub, Nat.cast_mul, Nat.cast_ofNat, linear_eq b, linear_eq b,
    line_arrays _ (b.half_time h)]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun d hd => ?_
  have hj' := Finset.mem_range.mp hj
  have hd' := Finset.mem_range.mp hd
  rw [hx.first j hj' d hd', count, hx.both hj' hd', Nat.cast_add]
  ring

theorem Represents.score_eq [NeZero s.q] [NeZero s.k] (hx : s.Represents x F)
    (b : s.Basis) (h : Fin 4) :
    (s.score x h.val : ZMod s.p) = (b.probe h).sample F := by
  rw [score, ZMod.natCast_mod, Nat.cast_mul, hx.factor_eq b, hx.factor_eq b, Probe.sample]

theorem score_lt (b : s.Basis) (x h : ℕ) : s.score x h < s.p :=
  Nat.mod_lt _ b.ppos

theorem Represents.paired [NeZero s.q] [NeZero s.k] (hx : s.Represents x F)
    (hy : s.Represents y G) (b : s.Basis) (hg : Linked F G)
    (h : ℕ) (hh : h < 4) : s.entry x false h = s.entry y true h := by
  let : Fact s.p.Prime := ⟨b.prime⟩
  have he := hg.sample (b.probe ⟨h, hh⟩)
  rw [← hx.score_eq, ← hy.score_eq] at he
  change (s.score x h : ZMod s.p) + s.score y h = 50 at he
  have ht : (s.entry x false h : ZMod s.p) = s.entry y true h := by
    have hl : s.score y h ≤ s.p+50 := le_trans (score_lt b y h).le (Nat.le_add_right _ _)
    simp only [entry, Bool.false_eq_true, ite_false, ite_true, ZMod.natCast_mod,
      Nat.cast_sub hl, Nat.cast_add, ZMod.natCast_self, Nat.cast_ofNat, zero_add]
    exact (eq_sub_iff_add_eq.mpr he)
  have hr : s.entry y true h < s.p := Nat.mod_lt _ b.ppos
  have hl : s.entry x false h < s.p := score_lt b x h
  have hv := congrArg ZMod.val ht
  rwa [ZMod.val_natCast_of_lt hl, ZMod.val_natCast_of_lt hr] at hv

end Stage

end ConductorDescent.Pentagon.Grid
