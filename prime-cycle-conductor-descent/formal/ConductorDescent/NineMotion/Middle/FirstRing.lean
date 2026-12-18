module

public import ConductorDescent.NineMotion.Middle.BatchValues
public import ConductorDescent.NineMotion.Middle.Lookup
import Mathlib.Tactic.Ring

/-!
# Testing the discriminant modulo 59

Both offsets are multiples of 59. They keep every
intermediate coefficient nonnegative and below 2^26,
where the quotient computation is exact.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Square

open Lanes

/-- The difference of the two evaluations, shifted by a multiple of 59. -/
def skew (xs : List ℕ) (k i : ℕ) :=
  single xs 59 3 (k+1) i - single xs 59 3 (28-k) i + 59*4096

/-- Integer representative of the discriminant at the proposed value x. -/
def disc (xs : List ℕ) (k x i : ℕ) :=
  2*(x:ℤ)*(single xs 59 3 (k+1) i + single xs 59 3 (28-k) i) +
    (59*256 - 3*(x:ℤ)^2) + (skew xs k i % 59)^2

/-- Pack the squared skew residues for all profiles in the batch. -/
@[expose] def asymmetry (xs : List ℕ) (k : ℕ) :=
  let n := xs.length
  let g := (batch xs 59 3 (k+1) : ℤ) - batch xs 59 3 (28-k) + 59*4096*stripe n 64
  squares n (reduce n g.toNat) 6

/-- Flag the discriminants that pass the square test modulo 59. -/
@[expose] def test (xs : List ℕ) (k x : ℕ) :=
  let n := xs.length
  let u := (batch xs 59 3 (k+1) : ℤ) + batch xs 59 3 (28-k)
  let v := 2*(x:ℤ)*u + (59*256 - 3*(x:ℤ)^2)*stripe n 64 + asymmetry xs k
  lookup n (reduce n v.toNat) 6

private theorem skew_bound (xs : List ℕ) (k i : ℕ) :
    0 ≤ skew xs k i ∧ skew xs k i < 2^26 := by
  have := small_bound xs (k+1) i
  have := small_bound xs (28-k) i
  unfold skew
  omega

theorem disc_bound (xs : List ℕ) (k i : ℕ) {x : ℕ} (hx : x < 64) :
    0 ≤ disc xs k x i ∧ disc xs k x i < 2^26 := by
  have hu := small_bound xs (k+1) i
  have hv := small_bound xs (28-k) i
  have hj : 0 ≤ skew xs k i % 59 ∧ skew xs k i % 59 ≤ 58 := by omega
  have h₁ : 0 ≤ 2*(x:ℤ) ∧ 2*(x:ℤ) ≤ 126 := by omega
  have h₂ : 0 ≤ single xs 59 3 (k+1) i + single xs 59 3 (28-k) i ∧
      single xs 59 3 (k+1) i + single xs 59 3 (28-k) i ≤ 370000 := by omega
  have := mul_le_mul h₁.2 h₂.2 h₂.1 (by decide)
  have := mul_nonneg h₁.1 h₂.1
  have := sq_nonneg (x:ℤ)
  have := sq_nonneg (skew xs k i % 59)
  have := pow_le_pow_left₀ (by omega : 0 ≤ (x:ℤ)) (by omega : (x:ℤ) ≤ 63) 2
  have := pow_le_pow_left₀ hj.1 hj.2 2
  unfold disc
  omega

private theorem asymmetric_word (xs : List ℕ) (k : ℕ) :
    (asymmetry xs k : ℤ) = word xs.length 64 (fun i => (skew xs k i % 59)^2) := by
  unfold asymmetry
  dsimp only
  rw [batch_word,batch_word,minus,stripe_word _ (by decide),times,plus]
  simp only [mul_one]
  have hr := reduced (n := xs.length) (f := skew xs k) (fun i _ => skew_bound xs k i)
  unfold skew at hr
  rw [← Int.toNat_natCast (reduce _ _),hr]
  exact square_word (f := fun i => skew xs k i % 59) (fun i _ => by omega)

private theorem read_disc (xs : List ℕ) (k x i : ℕ) :
    (disc xs k x i % 59).toNat =
      (necessary (x : ZMod 59) (positive 59 3 (xs.getD i 0) k)
        (negative 59 3 (xs.getD i 0) k)).val := by
  have he : ((disc xs k x i : ℤ) : ZMod 59) = necessary (x : ZMod 59)
      (positive 59 3 (xs.getD i 0) k) (negative 59 3 (xs.getD i 0) k) := by
    have h (a : ℤ) : ((a % 59 : ℤ) : ZMod 59) = ↑a := ZMod.intCast_mod a 59
    simp only [disc,skew,necessary,positive,negative,single,Int.cast_add,Int.cast_sub,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast,h,show (59:ZMod 59) = 0 by decide]
    ring
  rw [← he,← Int.toNat_natCast (ZMod.val _),ZMod.val_intCast]
  rfl

theorem test_bit (xs : List ℕ) (k : ℕ) {x i : ℕ} (hx : x < 64) (hi : i < xs.length) :
    (test xs k x).testBit (i*64) = table59.testBit
      (necessary (x : ZMod 59) (positive 59 3 (xs.getD i 0) k)
        (negative 59 3 (xs.getD i 0) k)).val := by
  unfold test
  dsimp only
  rw [batch_word,batch_word,plus,stripe_word _ (by decide),times,times,plus,
    asymmetric_word,plus]
  simp only [mul_one]
  have hr := reduced (n := xs.length) (f := disc xs k x) (fun i _ => disc_bound xs k i hx)
  unfold disc at hr
  rw [← Int.toNat_natCast (reduce _ _),hr,← read_disc]
  exact lookup_bit (f := fun i => disc xs k x i % 59) (fun i _ => by omega) hi

end ConductorDescent.NineMotion.Middle.Square
