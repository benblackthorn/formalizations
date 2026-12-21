module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalScale
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction on a hypercube with a tensor that may vary by
  processor, a thick cable on each edge and a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

public section
noncomputable section

namespace Multiset

/-! For finite `α`, there are at most `(Nat.card α+1)^n` multisets of
cardinality ≤ n over `α`. -/

variable {α : Type*}

/-- Embed multisets with `P m` and `m.card ≤ n` into `Fin n → Option α` via `Multiset.toList`. -/
def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]

variable [Finite α]

theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective

theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]

end Multiset

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- See file header. -/
structure Soup (s : Scale) where
  /-- Finite type of rows that can occur in the soup's multisets. -/
  Row : Type
  /-- Finite nonempty type indexing the soup's charges and thresholds. -/
  Coord : Type
  /-- Finite type of keys used to group the soup's rows. -/
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  /-- Charges emitted by each row. `Soup.FastData.charge_emits` bounds their support. -/
  charge : Row → Coord → ℤ
  /-- Charges emitted by each input bit. `Soup.FastData.ext_emits` bounds their support. -/
  extCharge : s.pid → Bool → Coord → ℤ
  /-- Threshold a total charge must not exceed (0 or 1) -/
  threshold : Coord → Bool
  /-- Integer exponent contributed by each occurrence of a row in the soup. -/
  exp : Row → ℤ
  /-- Integer factor in `{-1, 0, 1}` contributed by each occurrence of a soup row. -/
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  /-- Upper bound on the size of a valid soup multiset, counting repeated rows. -/
  cap : ℕ
  /-- Grouping key (not needed to define soup value) -/
  key : Row → Key

namespace Soup

attribute [instance] row_fin coord_fin coord_ne key_fin

variable {s : Scale} (S : Soup s)

/-- Sums the charge vectors of all row occurrences in a multiset. -/
@[expose]
def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
/-- Adds the integer exponents of all row occurrences in a multiset. -/
@[expose]
def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
/-- Multiplies the integer weights of all row occurrences in a multiset. -/
@[expose]
def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod

/-- Requires size at most the cap, exponent in `[-D, 0]`
and row plus input charges within thresholds. -/
structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat

/-- Type of row multisets that satisfy the soup's validity conditions for input `x`. -/
abbrev Config (x : s.Input) := {m // S.Valid x m}

instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)

/-- Returns the product of row weights times 2 to the multiset's total exponent. -/
@[expose]
def term (m : Multiset S.Row) : ℝ :=
  (2 : ℝ) ^ (S.exponent m) * S.weights m

/-- Sums the real-valued terms of all valid row multisets for input `x`. -/
@[expose]
def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
@[expose]
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

open Classical in
/-- Keeps the rows with key `k` in a multiset, preserving their multiplicities. -/
@[expose]
def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)

open Classical in
/--
Group sparsity counts the nonempty groups plus, in each group, the number
of coordinates with nonzero net charge (from the group's rows).
-/
@[expose]
def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})

/-- Bounds the soup's cap and requires bounded sparsity and
group sizes for every valid configuration. -/
structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)

/-- Final size budget is below host bandwidth even allowing large overheads. -/
@[expose]
def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)

theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), (2 : ℝ) ^ (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [ite_eq_left hi, term, hi]
  · intro j _ hj
    rw [ite_eq_right (by omega), Int.cast_zero, mul_zero]

end Soup

namespace Scale

variable (s : Scale)

/-- Type of indices `i` from 0 through `D` for the factors `2^(-i)`. -/
abbrev Pin := Fin (s.D+1)

/-- Type of bit assignments to a processor's `n` cable positions in each hypercube dimension. -/
abbrev Cables := Fin s.L → Fin s.n → Bool

/-- Flip pid in one hypercube dimension. -/
@[expose]
def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j

theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]

/-- Each cable is shared by its two processors in reverse order. -/
@[expose]
def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev

/-- Type of cable assignments whose bits match in reverse order across every hypercube edge. -/
abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}

end Scale

/-- See file header. -/
abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ

namespace Host

variable {s : Scale} (F : Host s)

/-- For input `x` and pin `i`, sums products of local host values over all wirings. -/
@[expose]
def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)

/-- For input `x`, sums the host's pin counts with weight `2^(-i)` at pin `i`. -/
@[expose]
def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, (2 : ℝ) ^ (-(i.val : ℤ)) * F.pinCounts x i

/-- To show `F.val x = 1 + S.val x` (for diagonalization), it suffices to check
integer pin counts. -/
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [ite_eq_right (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]

end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
