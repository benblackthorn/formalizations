module

public import ConductorDescent.Interval.Small.Eight.Forced
public import ConductorDescent.Interval.Small.Nine.Charge

/-!
# Reading the two integer comparisons
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


open NineSites (Charge entry probeWeight edge matrix digit dot)

theorem expand (f : ℕ → ℕ) : eight f = ∑ i : Fin 8, f i.val := by
  rw [Fin.sum_univ_eight]
  rfl

/-- Sum the selected probe values, padding each omitted pair with the diagonal weight. -/
@[expose]
def pool (f : ℕ → ℕ) (p : ℕ → ℕ → Bool) : ℤ :=
  ∑ i : Fin 8, ∑ j : Fin 8,
    if p i.val j.val then entry probeWeight (f i.val) (f j.val) else probeWeight 0

theorem diagonal (i : ℕ) : entry probeWeight i i = probeWeight 0 := by
  rw [entry, ite_eq_left rfl, Nat.add_sub_cancel_left]

theorem account (f : ℕ → ℕ) (p : ℕ → ℕ → Bool) : Charge f (select p) (pool f p) 64 := by
  unfold select pool
  simp only [expand]
  apply Charge.sum _ _ 8
  intro i
  apply Charge.sum _ _ 1
  intro j
  split
  · exact Charge.one _ (by omega) (by omega)
  rw [← diagonal (f 0)]
  exact Charge.one _ (by decide) (by decide)

theorem coarse_read (r : Index) :
    r.coarse = pool (word r.n) (across r.x) - 28 * probeWeight 0 := by
  have read := (account (word r.n) (across r.x)).read (by decide)
  rw [Index.coarse, Index.low, read, threshold]
  simp only [NineSites.probeWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem fine_read (r : Index) (cyc : Bool) :
    r.fine cyc = r.coarse +
      17 * (pool (word r.n) (within r.x r.y) - 46 * probeWeight 0) +
      127 * (pool (word r.n) (bridge cyc r.x r.y) - 46 * probeWeight 0) := by
  have a := account (word r.n)
  have joint := ((a (across r.x)).add ((a (within r.x r.y)).scale 17)).add
    ((a (bridge cyc r.x r.y)).scale 127)
  rw [Index.fine, Index.high, selector, joint.read (by decide), bound, threshold, coarse_read]
  simp only [NineSites.probeWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end ConductorDescent.Interval.Small.EightSites
