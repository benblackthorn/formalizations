module

public import Cyc22EraseFourPairPacket
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.GroupTheory.OrderOfElement

public section

noncomputable section
namespace Cyc22Tiny11.Orbit.PairGate
open scoped BigOperators Classical
open TwoHits

variable {K : Type} [Field K]

/-- Powers of 2 in positive F_11 key order. Zero is never decoded. -/
@[expose] def digit (x : F) : ℕ :=
  match x.val with
  | 1 => 0 | 2 => 1 | 4 => 2 | 8 => 3 | 5 => 4
  | 10 => 5 | 9 => 6 | 7 => 7 | 3 => 8 | 6 => 9
  | _ => 0

/-- Power of two assigned to the digit of a marked key. -/
@[expose] def weight (x : F) : ℕ := 2 ^ digit x

theorem scale_key : ∀ x : F, x ≠ 0 → (2:F)^digit x = x := by decide

/-- Normalize the top-left frequency to 1. The opposite corner is then
v+w-1. This test concerns the exponents only, not any physical masks. -/
theorem separated : ∀ v w : F, v ≠ 0 → w ≠ 0 → v ≠ 1 → w ≠ 1 →
    v+w-1 ≠ 0 → (1 + weight (v+w-1)) % 31 ≠ (weight v + weight w) % 31 := by
  decide

theorem orbit_power (P : Place K) (p : F → Bool) (a : F) (n : ℕ) :
    value P.z p ((2:F)^n*a) = (value P.z p a)^((2:ℕ)^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (2:F),mul_assoc,double_value,ih,pow_succ (2:ℕ),pow_mul]

theorem scale (P : Place K) (p : F → Bool) (a : F) {x : F} (hx : x ≠ 0) :
    value P.z p (x*a) = (value P.z p a)^weight x := by
  have h := orbit_power P p a (digit x)
  rwa [scale_key x hx] at h

theorem period (P : Place K) {p : F → Bool} (split : SplitMask p)
    {a : F} (ha : a ≠ 0) : (value P.z p a)^1023 = 1 := by
  have nonzero : value P.z p a ≠ 0 := gate_nonzero P split ha
  have g := orbit_power P p a 10
  rw [show (2:F)^10 = 1 by decide,one_mul] at g
  apply mul_right_cancel₀ nonzero
  rw [one_mul,← pow_succ]
  exact g.symm

theorem ban {β : K} {i j : ℕ} (h : β^1023 = 1)
    (eq : β^i = β^j) (ne : i % 31 ≠ j % 31) : β^33 = 1 := by
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  by_contra bad
  have b : (β^33)^31 = 1 := by rw [← pow_mul]; exact h
  have prim : IsPrimitiveRoot (β^33) 31 :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_eq_prime b bad)
  apply ne
  apply prim.injOn_pow (Finset.mem_range.mpr (Nat.mod_lt i (by decide : (0:ℕ) < 31)))
    (Finset.mem_range.mpr (Nat.mod_lt j (by decide : (0:ℕ) < 31)))
  dsimp only
  rw [prim.eq_orderOf, pow_mod_orderOf, pow_mod_orderOf, ← pow_mul, ← pow_mul,
    Nat.mul_comm 33 i,Nat.mul_comm 33 j,pow_mul,pow_mul,eq]

end Cyc22Tiny11.Orbit.PairGate
end
