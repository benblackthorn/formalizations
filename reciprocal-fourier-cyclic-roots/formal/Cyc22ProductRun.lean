module

public import Cyc22ProductChart
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

/- The period is imposed by the actual full product, not by presuming
   the coordinates are units. No field is required for these identities. -/
noncomputable section
namespace Cyc22.LengthInterface.Cycle
open scoped BigOperators Classical
variable {R : Type} [CommRing R]

/-- Product over a cyclic run of the given length and starting position. -/
@[expose] def run (v : G → R) (i : G) (n : ℕ) : R :=
  ∏ a ∈ Finset.range n, v (i + (a : G))

/-- Product one with all nontrivial cyclic sums of consecutive products zero. -/
@[expose] def WordOK (v : G → R) : Prop :=
  (∏ i, v i) = 1 ∧ ∀ k : G, k ≠ 0 → (∑ i : G, run v i k.val) = 0

/-- Prefix product from zero up to the chosen coordinate. -/
@[expose] def pre (v : G → R) (i : G) : R := run v 0 i.val
/-- Remaining cyclic product from the selected site to the end of the word. -/
@[expose] def tail (v : G → R) (i : G) : R := run v i (22 - i.val)
/-- Next coordinate multiplied by the inverse at the current site. -/
@[expose] def ratio (X D : G → R) (i : G) : R := X (i + 1) * D i

theorem run_split (v : G → R) (i : G) (m n : ℕ) :
    run v i (m + n) = run v i m * run v (i + (m : G)) n := by
  unfold run
  rw [Finset.prod_range_add]
  simp only [Nat.cast_add, add_assoc]

theorem full (v : G → R) : run v 0 22 = ∏ i, v i := by
  unfold run
  apply Finset.prod_bij (fun (a : ℕ) _ => (a : G))
  · intro a ha
    exact Finset.mem_univ _
  · intro a ha b hb e
    have h := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at h
    exact h
  · intro b _
    exact ⟨b.val, Finset.mem_range.mpr (ZMod.val_lt b), ZMod.natCast_zmod_val b⟩
  · intro a _
    rw [zero_add]

theorem pre_zero (v : G → R) : pre v 0 = 1 := by
  simp [pre, run]

theorem address (v : G → R) (hv : (∏ i, v i) = 1) (n : ℕ) :
    pre v (n : G) = run v 0 n := by
  have hp (m k : ℕ) : run v 0 (m + 22 * k) = run v 0 m := by
    induction k with
    | zero => simp only [Nat.mul_zero, Nat.add_zero]
    | succ k ih =>
      have he : m + 22 * (k + 1) = 22 + (m + 22 * k) := by ring
      rw [he, run_split, full, hv, ZMod.natCast_self, zero_add, one_mul, ih]
  unfold pre
  rw [ZMod.val_natCast]
  have he := hp (n % 22) (n / 22)
  rw [Nat.mod_add_div] at he
  exact he.symm

theorem pre_shift (v : G → R) (hv : (∏ i, v i) = 1) (i : G) (n : ℕ) :
    pre v (i + (n : G)) = pre v i * run v i n := by
  have he := address v hv (i.val + n)
  rw [Nat.cast_add, ZMod.natCast_zmod_val, run_split, zero_add,
    ZMod.natCast_zmod_val] at he
  exact he

theorem pre_tail (v : G → R) (hv : (∏ i, v i) = 1) (i : G) :
    pre v i * tail v i = 1 := by
  have he := run_split v 0 i.val (22 - i.val)
  rw [Nat.add_sub_of_le (ZMod.val_lt i).le, full, hv, zero_add, ZMod.natCast_zmod_val] at he
  exact he.symm

theorem read_run (v : G → R) (hv : (∏ i, v i) = 1) (i : G) (n : ℕ) :
    pre v (i + (n : G)) * tail v i = run v i n := by
  rw [pre_shift v hv, mul_right_comm, pre_tail v hv, one_mul]

theorem ratio_pre (v : G → R) (hv : (∏ i, v i) = 1) :
    ratio (pre v) (tail v) = v := by
  funext i
  have he := read_run v hv i 1
  simpa [ratio, run] using he

theorem telescope (X D : G → R) (hd : ∀ i, X i * D i = 1) (i : G) (n : ℕ) :
    run (ratio X D) i n = X (i + (n : G)) * D i := by
  induction n with
  | zero => simp [run, hd]
  | succ n ih =>
    have step : run (ratio X D) i (n + 1) =
        run (ratio X D) i n * ratio X D (i + (n : G)) :=
      Finset.prod_range_succ _ _
    rw [step, ih, Nat.cast_succ, ← add_assoc]
    unfold ratio
    calc
      _ = (X (i + (n : G)) * D (i + (n : G))) * (X (i + (n : G) + 1) * D i) := by ring
      _ = _ := by rw [hd, one_mul]

end Cyc22.LengthInterface.Cycle
end
