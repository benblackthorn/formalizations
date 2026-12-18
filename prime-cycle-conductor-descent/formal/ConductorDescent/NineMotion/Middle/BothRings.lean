module

public import ConductorDescent.NineMotion.Middle.FirstRing
public import ConductorDescent.NineMotion.Middle.Harvest

/-!
# A second modulus for the surviving comparisons

At 59 run all comparisons with one autocorrelation at
once. At 233 only read the surviving positions. A zero
mask at any stage ends that comparison.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes Pentagon.Binary

/-- Keep indices with the prescribed size of the third mask. -/
@[expose] def same (xs : List ℕ) (size : ℕ) :=
  OddCatalog.small (fun b => vector (fun c => if c >>> 174 = b then 1 else 0) xs) size

/-- Reuse the same square table for each value of one autocorrelation. -/
@[expose] def trials (xs : List ℕ) (x k : ℕ) :=
  OddCatalog.small (fun t => OddCatalog.small (fun a =>
    OddCatalog.small (fun b => test xs t (8*a+b)) (x%8)) (x/8)) k

/-- Mark the indices of all profiles of the required size that survive the first k
comparisons modulo 59. -/
@[expose] def hits (xs : List ℕ) (u : ℕ) : ℕ → ℕ
  | 0 => same xs (sizeOfMask u)
  | k+1 =>
    let z := hits xs u k
    if z = 0 then 0 else z &&& trials xs (at59 u k) k

/-- Read the field for profile i at character j in the batch modulo 233. -/
@[expose] def last (xs : List ℕ) (i j : ℕ) := piece (batch xs 233 2 j) (i*64) 64

/-- Check the first k comparisons modulo 233 at profile i. -/
@[expose] def second (xs : List ℕ) (u i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => second xs u i k &&
      table233.testBit (necessary (at233 u k : ZMod 233)
        (last xs i (k+1)) (last xs i (28-k))).val

/-- For a list of at most 1024 profiles, test whether every profile of the required size
fails at least one of the fourteen comparisons at one of the two primes. -/
@[expose] def miss (xs : List ℕ) (u : ℕ) :=
  let z := hits xs u 14
  if z = 0 then true else (Rows.addresses z 0 16).all fun t => !(second xs u (t/64) 14)

variable {xs : List ℕ} {i k u : ℕ}

private theorem start (hi : i < xs.length) (h : Pass u (xs.getD i 0)) :
    (same xs (sizeOfMask u)).testBit (i*64) = true := by
  let f := fun j => (↑(if (xs.getD j 0) >>> 174 = sizeOfMask u then 1 else 0 : ℕ) : ℤ)
  have hf : fits xs.length 64 f := by
    intro j _
    unfold f
    split <;> decide
  rw [same,OddCatalog.small_eq,← Int.toNat_natCast (vector _ _),vector_word]
  have he := bit hf hi (show 0 < 64 by decide)
  unfold f at he
  rw [Nat.add_zero,h.size,ite_eq_left rfl] at he
  exact he.trans (by decide)

theorem first_pass (hi : i < xs.length) (h : Pass u (xs.getD i 0)) (hk : k ≤ 14) :
    (hits xs u k).testBit (i*64) = true := by
  induction k with
  | zero => exact start hi h
  | succ k ih =>
    have he := ih (by omega)
    have hn : hits xs u k ≠ 0 := by
        intro hz
        rw [hz,Nat.zero_testBit] at he
        exact Bool.noConfusion he
    rw [hits,ite_eq_right hn,Nat.testBit_and,he,Bool.true_and,trials,OddCatalog.small_eq,
      OddCatalog.small_eq,OddCatalog.small_eq,Nat.div_add_mod,test_bit _ _ (at59_lt _ _) hi]
    exact h.first k hk

private theorem read_last (hi : i < xs.length) (j : ℕ) :
    last xs i j = probe 233 2 j (field 233 (xs.getD i 0)) := by
  rw [last,← Int.toNat_natCast (batch _ _ _ _),batch_word,Lanes.read (large_fit xs j)
    (by decide) hi,single,Int.toNat_natCast]

private theorem second_pass (hi : i < xs.length) (h : Pass u (xs.getD i 0)) (hk : k ≤ 14) :
    second xs u i k = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [second,ih (by omega),Bool.true_and,read_last hi,read_last hi]
    exact h.second k hk

theorem excluded (hl : xs.length ≤ 1024) (hm : miss xs u = true)
    {c : ℕ} (hc : c ∈ xs) : ¬Pass u c := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
  intro h
  have hp : Pass u (xs.getD i 0) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact h
  have he := first_pass hi hp le_rfl
  have hn : hits xs u 14 ≠ 0 := by
    intro hz
    rw [hz,Nat.zero_testBit] at he
    exact Bool.noConfusion he
  have hg := Rows.included (by omega : i*64 < 2^16) he 0
  rw [Nat.zero_add] at hg
  simp only [miss,ite_eq_right hn,List.all_eq_true] at hm
  have h₀ := hm (i*64) hg
  rw [Nat.mul_div_cancel _ (by decide : 0 < 64),second_pass hi hp le_rfl] at h₀
  exact Bool.noConfusion h₀

end ConductorDescent.NineMotion.Middle.Square
