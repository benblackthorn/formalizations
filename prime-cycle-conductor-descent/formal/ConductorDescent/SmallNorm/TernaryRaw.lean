module

public import ConductorDescent.Support.NatOps
public import ConductorDescent.SmallNorm.TernaryMatrix

/-!
# A traversal of the 55 pairs of sites

Use both directions of an unordered pair, in fields separated by
seventy bits. At step k add the contributions of the new occurrence
against those already read. Each partial sum is then independent
of all later positions.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Ten.Fibre Finset Fin.CommRing

/-- Contribution indexed by two occurrences and the first of two inverse lags. -/
abbrev PairTerms := ℕ → ℕ → ℕ → ℕ

/-- Pack both directed weights of a pair into lag fields seventy bits apart. -/
@[expose]
def pairTerm (M : ℕ → ℕ → ℕ) (x y j : ℕ) :=
  dsimp% only [NatOps.add, NatOps.mul, NatOps.shl]
    (M x y + (M y x <<< 70)) <<< (14 * j)

/-- Accumulated terms for one unordered pair among the first 2 occurrences. -/
@[expose]
def raw1 (F : PairTerms) (a b : ℕ) :=
  dsimp% only [NatOps.add]
    0 + F a b 0

/-- Accumulated terms for 3 unordered pairs among the first 3 occurrences. -/
@[expose]
def raw2 (F : PairTerms) (a b c : ℕ) :=
  dsimp% only [NatOps.add]
    raw1 F a b + F a c 1 + F b c 0

/-- Accumulated terms for 6 unordered pairs among the first 4 occurrences. -/
@[expose]
def raw3 (F : PairTerms) (a b c d : ℕ) :=
  dsimp% only [NatOps.add]
    raw2 F a b c + F d a 0 + F d b 1 + F c d 3

/-- Accumulated terms for 10 unordered pairs among the first 5 occurrences. -/
@[expose]
def raw4 (F : PairTerms) (a b c d e : ℕ) :=
  dsimp% only [NatOps.add]
    raw3 F a b c d + F e a 3 + F b e 1 + F c e 0 + F d e 2

/-- Accumulated terms for 15 unordered pairs among the first 6 occurrences. -/
@[expose]
def raw5 (F : PairTerms) (a b c d e f : ℕ) :=
  dsimp% only [NatOps.add]
    raw4 F a b c d e + F f a 1 + F b f 3 + F f c 2 + F f d 0 + F f e 4

/-- Accumulated terms for 21 unordered pairs among the first 7 occurrences. -/
@[expose]
def raw6 (F : PairTerms) (a b c d e f g : ℕ) :=
  dsimp% only [NatOps.add]
    raw5 F a b c d e f + F a g 2 + F g b 3 + F c g 1 + F d g 4 + F e g 0 + F g f 4

/-- Accumulated terms for 28 unordered pairs among the first 8 occurrences. -/
@[expose]
def raw7 (F : PairTerms) (a b c d e f g h : ℕ) :=
  dsimp% only [NatOps.add]
    raw6 F a b c d e f g + F a h 3 + F h b 2 + F h c 4 + F h d 1 + F e h 4 + F h f 0 +
      F g h 2

/-- Accumulated terms for 36 unordered pairs among the first 9 occurrences. -/
@[expose]
def raw8 (F : PairTerms) (a b c d e f g h i : ℕ) :=
  dsimp% only [NatOps.add]
    raw7 F a b c d e f g h + F a i 4 + F b i 2 + F i c 3 + F i d 4 + F e i 1 + F i f 2 +
      F g i 0 + F h i 3

/-- Accumulated terms for 45 unordered pairs among the first 10 occurrences. -/
@[expose]
def raw9 (F : PairTerms) (a b c d e f g h i j : ℕ) :=
  dsimp% only [NatOps.add]
    raw8 F a b c d e f g h i + F j a 2 + F j b 4 + F c j 4 + F d j 3 + F e j 2 + F j f 1 +
      F j g 3 + F j h 0 + F i j 1

/-- Accumulated terms for 55 unordered pairs among the first 11 occurrences. -/
@[expose]
def raw10 (F : PairTerms) (a b c d e f g h i j k : ℕ) :=
  dsimp% only [NatOps.add]
    raw9 F a b c d e f g h i j + F k a 4 + F b k 4 + F c k 2 + F k d 2 + F k e 3 + F f k 3 +
      F g k 1 + F k h 1 + F i k 0 + F k j 0

/-- Each pair specifies the selected lag and the starting site. -/
private def itinerary : List (Fin 5 × Fin 11) :=
  [(0, 0), (1, 0), (0, 1), (0, 10), (1, 10), (3, 2), (3, 3), (1, 1), (0, 2),
   (2, 10), (1, 9), (3, 1), (2, 9), (0, 9), (4, 9), (2, 0), (3, 4), (1, 2),
   (4, 10), (0, 3), (4, 4), (3, 0), (2, 8), (4, 8), (1, 8), (4, 3), (0, 8),
   (2, 4), (4, 0), (2, 1), (3, 5), (4, 5), (1, 3), (2, 5), (0, 4), (3, 8),
   (2, 7), (4, 7), (4, 2), (3, 10), (2, 3), (1, 7), (3, 7), (0, 7), (1, 5),
   (4, 6), (4, 1), (2, 2), (2, 6), (3, 6), (3, 9), (1, 4), (1, 6), (0, 5),
   (0, 6)]

private theorem complete : itinerary.toFinset = univ := by decide +kernel

private theorem once : itinerary.Nodup := by decide +kernel

private def pairAt (F : PairTerms) (p : Equiv.Perm (Fin 11)) (j : Fin 5 × Fin 11) :=
  F (atTime p j.2).val (atTime p (j.2 + lag (front j.1))).val j.1.val

private theorem expand (F : PairTerms) (p : Equiv.Perm (Fin 11)) :
    ∑ j, pairAt F p j =
      raw10 F (p 0).val (p 1).val (p 2).val (p 3).val (p 4).val (p 5).val
        (p 6).val (p 7).val (p 8).val (p 9).val (p 10).val := by
  rw [← complete, List.sum_toFinset _ once, List.sum_eq_foldl_nat]
  rfl

private theorem pair_sum (M : ℕ → ℕ → ℕ) (p : Equiv.Perm (Fin 11)) (j : Fin 5) :
    16384 ^ j.val * Ternary.count M p (front j) +
      (16384 ^ j.val * Ternary.count M p (back j)) * 2 ^ 70 =
        ∑ i, pairAt (pairTerm M) p (j, i) := by
  rw [count_reverse, Ternary.count, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [pairAt, pairTerm, ← NatOps.shl, ← NatOps.add, ← NatOps.mul,
    Nat.shiftLeft_eq, pow_mul, show (2 : ℕ) ^ 14 = 16384 from rfl]
  rw [add_mul, mul_comm _ (16384 ^ j.val), mul_comm _ (16384 ^ j.val), mul_assoc]

theorem raw_eq (M : ℕ → ℕ → ℕ) (p : Equiv.Perm (Fin 11)) :
    number 16384 (Ternary.count M p) =
      raw10 (pairTerm M) (p 0).val (p 1).val (p 2).val (p 3).val (p 4).val (p 5).val
        (p 6).val (p 7).val (p 8).val (p 9).val (p 10).val := by
  rw [← expand, Fintype.sum_prod_type, split_ten, number, number, Nat.shiftLeft_eq,
    sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => pair_sum M p j

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
