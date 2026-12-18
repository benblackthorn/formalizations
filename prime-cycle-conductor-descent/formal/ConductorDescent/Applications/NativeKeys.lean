module

public import ConductorDescent.Applications.OddOrder

/-!
# Comparing a key with its opposite

Read the smaller of the forward and opposite versions first.
The order within an equal group uses a sign bit, then the row bits.
Increasing full keys therefore have nondecreasing minima.
-/

public section

namespace ConductorDescent.Nineteen.SignedKeys

open OddCatalog

/-- At each row position choose the smaller of two n-bit words. -/
@[expose]
def canon (f g : ℕ → ℕ) (n j : ℕ) := choose (gt f g n) (g j) (f j)

/-- Concatenation of the row, sign and minimum, from low to high. -/
@[expose]
def tag (r f g : ℕ → ℕ) (k n j : ℕ) :=
  if j < k then r j else if j == k then gt f g n else canon f g n (j-(k+1))

/-- Read a single n-bit word from the columns at position i. -/
@[expose]
def value (f : ℕ → ℕ) (n i : ℕ) : ℕ := rank (fun j => (f j).testBit i) n

/-- The full sorting key for a row with k bits and an n-bit projection. -/
@[expose]
def stamp (r f g : ℕ → ℕ) (k n i : ℕ) : ℕ := value (tag r f g k n) (k+1+n) i

theorem rank_congr {f g : ℕ → Bool} {n : ℕ} (h : ∀ j < n, f j = g j) :
    rank f n = rank g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank, rank, ih (fun j hj => h j (by omega)), h n (by omega)]

variable {r f g : ℕ → ℕ} {i j n k : ℕ}

theorem polarity (hi : i < width) :
    (gt f g n).testBit i = true ↔ value g n i < value f n i :=
  gt_bit hi

theorem minimum (hi : i < width) :
    value (canon f g n) n i = min (value f n i) (value g n i) := by
  cases hb : (gt f g n).testBit i with
  | true =>
    rw [Nat.min_eq_right ((polarity hi).mp hb).le]
    exact rank_congr fun _ _ => by rw [canon, choose_bit hi, hb]; rfl
  | false =>
    have hn : value f n i ≤ value g n i := by
      apply Nat.le_of_not_gt
      intro ht
      exact Bool.false_ne_true (hb.symm.trans ((polarity hi).mpr ht))
    rw [Nat.min_eq_left hn]
    exact rank_congr fun _ _ => by rw [canon, choose_bit hi, hb]; rfl

theorem stamp_mono (h : stamp r f g k n i ≤ stamp r f g k n j) :
    value (canon f g n) n i ≤ value (canon f g n) n j := by
  have ht := rank_high (n := k+1) (m := n) (f := fun a => (tag r f g k n a).testBit i)
    (g := fun a => (tag r f g k n a).testBit j) h
  have he (a : ℕ) : tag r f g k n (k+1+a) = canon f g n a := by
    rw [tag, ite_eq_right (by omega), beq_eq_false_iff_ne.mpr (by omega), Nat.add_sub_cancel_left]
    rfl
  simp only [he] at ht
  exact ht

theorem same_stamp (hi : i < width) (hj : j < width)
    (hr : ∀ t < k, (r t).testBit i = (r t).testBit j)
    (hf : ∀ t, (f t).testBit i = (f t).testBit j)
    (hg : ∀ t, (g t).testBit i = (g t).testBit j) :
    stamp r f g k n i = stamp r f g k n j := by
  have hp : (gt f g n).testBit i = (gt f g n).testBit j := by
    apply Bool.eq_iff_iff.mpr
    rw [polarity hi, polarity hj, value, value, value, value]
    simp only [hf, hg]
  apply rank_congr
  intro t _
  rw [tag]
  split
  · exact hr _ (by assumption)
  split
  · exact hp
  rw [canon, choose_bit hi, choose_bit hj, hp, hf, hg]

end ConductorDescent.Nineteen.SignedKeys
