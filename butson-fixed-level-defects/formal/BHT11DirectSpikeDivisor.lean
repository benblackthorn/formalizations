module

public import BHT11DirectSpike
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectSpikeTower

public section

namespace BHT11Direct.SpikeCheck

private theorem project_nat {q p : ℕ} [NeZero q] (pd : p ∣ q) (x : ℕ) :
    ((x : ZMod q).val : ZMod p) = (x : ZMod p) := by
  have zero : (q : ZMod p) = 0 := by
    obtain ⟨m, e⟩ := pd
    rw [e, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have same_cast (n : ℕ) : ((n % q : ℕ) : ZMod p) = (n : ZMod p) := by
    calc
      _ = ((n % q : ℕ) : ZMod p) + (q : ZMod p) * ((n / q : ℕ) : ZMod p) := by
        rw [zero, zero_mul, add_zero]
      _ = ((n % q + q * (n / q) : ℕ) : ZMod p) := by rw [Nat.cast_add, Nat.cast_mul]
      _ = _ := by rw [Nat.mod_add_div]
  have rem : (x : ZMod q).val % q = x % q :=
    (ZMod.natCast_eq_natCast_iff _ x q).mp (ZMod.natCast_zmod_val (x : ZMod q))
  exact (same_cast _).symm.trans ((congrArg (fun n : ℕ => (n : ZMod p)) rem).trans (same_cast x))

/-- Reduce a residue modulo the level to its image modulo a prime divisor. -/
def reduction {q p : ℕ} [NeZero q] (pd : p ∣ q) : ZMod q →+* ZMod p where
  toFun x := (x.val : ZMod p)
  map_one' := by simpa only [Nat.cast_one] using project_nat pd 1
  map_zero' := by simpa only [Nat.cast_zero] using project_nat pd 0
  map_add' x y := by
    simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using project_nat pd (x.val + y.val)
  map_mul' x y := by
    simpa only [Nat.cast_mul, ZMod.natCast_zmod_val] using project_nat pd (x.val * y.val)

theorem clock_root {q p : ℕ} [NeZero q] {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) {m : ℕ} (e : q = p*m) :
    IsPrimitiveRoot (ζ^m) p := by
  have hm : m ≠ 0 := by
    intro z
    exact NeZero.ne q (e.trans (by rw [z, mul_zero]))
  constructor
  · rw [← pow_mul, mul_comm m p, ← e, hz.pow_eq_one]
  · intro n eq
    have div : q ∣ m*n := (hz.pow_eq_one_iff_dvd _).mp (by rw [pow_mul]; exact eq)
    obtain ⟨k, hk⟩ := div
    refine ⟨k, mul_left_cancel₀ hm ?_⟩
    rw [hk, e]
    ring

theorem divisor_witness {q p : ℕ} [NeZero q] [NeZero p]
    [Fintype ((ZMod q)ˣ)] {ζ : ℂ}
    (h : ¬ BHT11Levels.exceptional q)
    (M : Fintype.card ((ZMod q)ˣ) = Nat.totient q)
    (hz : IsPrimitiveRoot ζ q) {m : ℕ} (e : q = p*m) :
    BHT11Levels.witness q p (q^4) 0 (fun r => H q p r ζ (ζ^m)) :=
  literal_witness h M hz (clock_root hz e) (reduction (show p ∣ q from ⟨m, e⟩))

end BHT11Direct.SpikeCheck
