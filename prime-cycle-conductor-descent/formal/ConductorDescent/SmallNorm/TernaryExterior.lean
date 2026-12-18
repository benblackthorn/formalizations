module

public import ConductorDescent.SmallNorm.TernaryColours

/-!
# Computing the exterior profiles for sparse readings

For each ordered pair of distinct classes, accumulate the ten
lag sums of the cubic products. The contribution of a matching
is a weighted sum of at most three such columns. We reduce the
entries of each column before adding them.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary Ten.Fibre Finset Fin.CommRing

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {k l : ℕ} {q z : ℂ}

/-- Cubic weight of a directed class pair, zero off that pair. -/
@[expose]
def entryAt (i j x y : ℕ) :=
  if x / 15 = i ∧ y / 15 = j then 2 ^ gap3 x y else 0

/-- Matrix of cubic weights on occurrences for the specified directed class pair. -/
@[expose]
def edges (n k i j : ℕ) : ℕ → ℕ → ℕ :=
  fun x y => entryAt i j (valueAt n k x) (valueAt n k y)

/-- Ten packed cubic sums modulo seven for one ordered pair of classes. -/
@[expose]
def Item.column (x : Item) (i j : ℕ) := reduce (x.read (edges x.n x.k i j))

/-- Scaled column for one matching slot, with zero for the unused value twelve. -/
@[expose]
def Item.contribution (x : Item) (i v : ℕ) :=
  if v = 12 then 0 else reduce (2 ^ (v % 3) * x.column i (v / 3))

/-- Select the contribution of one of twelve target and exponent choices or no edge. -/
@[expose]
def Item.lookup (x : Item) (i v : ℕ) :=
  if v < 6 then
    if v < 3 then
      if v = 0 then x.contribution i 0 else
      if v = 1 then x.contribution i 1 else x.contribution i 2
    else
      if v = 3 then x.contribution i 3 else
      if v = 4 then x.contribution i 4 else x.contribution i 5
  else if v < 9 then
    if v = 6 then x.contribution i 6 else
    if v = 7 then x.contribution i 7 else x.contribution i 8
  else if v < 12 then
    if v = 9 then x.contribution i 9 else
    if v = 10 then x.contribution i 10 else x.contribution i 11
  else 0

theorem Item.lookup_slot (x : Item) (l i : ℕ) :
    x.lookup i (slot l i) = x.contribution i (slot l i) := by
  have lt : slot l i < 13 := Nat.mod_lt _ (by decide)
  generalize slot l i = v at lt ⊢
  interval_cases v <;> rfl

/-- Packed profile formed by adding the four matching contributions. -/
@[expose]
def Item.exterior (x : Item) (l : ℕ) :=
  encode (x.lookup 0 (slot l 0) + x.lookup 1 (slot l 1) +
    x.lookup 2 (slot l 2) + x.lookup 3 (slot l 3)) 0

private theorem two_small (i : ℕ) : 2 ^ (i % 3) ≤ 4 := by
  exact (by decide : ∀ a : Fin 3, 2 ^ a.val ≤ 4) ⟨i % 3, by omega⟩

private theorem edge_small (n k i j : ℕ) (p : Equiv.Perm (Fin 11)) (s : Fin 10) :
    Ternary.count (edges n k i j) p s ≤ 70 := by
  unfold Ternary.count
  calc
    _ ≤ ∑ _a : Fin 11, 4 := by
      apply sum_le_sum
      intro a _
      unfold edges entryAt
      split
      · exact two_small _
      decide
    _ ≤ 70 := by simp

private def source (c : Candidate A) (i v : ℕ) (s : Fin 10) :=
  if v = 12 then 0 else
    (2 ^ (v % 3) * (Ternary.count (edges c.n c.ticket i (v / 3)) c.p s % 7)) % 7

private theorem contribution_eq (c : Candidate A) (i v : ℕ) :
    c.item.contribution i v = number 16384 (source c i v) := by
  by_cases e : v = 12
  · simp [Item.contribution, e, source, number]
  rw [Item.contribution, ite_eq_right e, Item.column, c.read,
    reduce_eq (edge_small _ _ _ _ _), number_mul, reduce_eq]
  · apply congrArg (number 16384)
    funext j
    simp only [source, e, ↓reduceIte]
    rfl
  exact fun _ => (Nat.mul_le_mul (two_small _) (Nat.le_of_lt_succ
    (Nat.mod_lt _ (by decide : 0 < 7)))).trans (by decide)

private theorem source_small (c : Candidate A) (i v : ℕ) (s : Fin 10) :
    source c i v s ≤ 6 := by unfold source; split_ifs <;> omega

private theorem pack (c : Candidate A) (l : ℕ) :
    c.item.exterior l = bundle (fun s => ∑ i : Fin 4,
      (source c i.val (slot l i.val) s : ZMod 7)) := by
  rw [Item.exterior, Item.lookup_slot, Item.lookup_slot, Item.lookup_slot, Item.lookup_slot,
    contribution_eq, contribution_eq, contribution_eq, contribution_eq,
    number_add, number_add, number_add, encode_eq _ (by decide)]
  · simp only [bundle, Function.comp_def, Fin.sum_univ_four, Nat.cast_add, Nat.cast_zero, add_zero]
    rfl
  intro s
  have a := source_small c 0 (slot l 0) s
  have b := source_small c 1 (slot l 1) s
  have d := source_small c 2 (slot l 2) s
  have e := source_small c 3 (slot l 3) s
  omega

private def oneTerm (i v x y : ℕ) : ZMod 7 :=
  if v = 12 then 0 else 2 ^ (v % 3) * entryAt i (v / 3) x y

private theorem source_val (c : Candidate A) (i v : ℕ) (s : Fin 10) :
    (source c i v s : ZMod 7) = ∑ t, oneTerm i v
      (valueAt c.n c.ticket (atTime c.p t).val)
      (valueAt c.n c.ticket (atTime c.p (t + lag s)).val) := by
  by_cases e : v = 12
  · simp [oneTerm, source, e]
  have residue (n : ℕ) : ((n % 7 : ℕ) : ZMod 7) = n := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  rw [source, ite_eq_right e, residue, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, residue,
    Ternary.count, Nat.cast_sum, mul_sum]
  simp only [oneTerm, ite_eq_right e, edges]

private theorem term_sum (l x y : ℕ) (hx : x / 15 < 4) (hy : y / 15 < 4) :
    (∑ i : Fin 4, oneTerm i.val (slot l i.val) x y) =
      arc l (x / 15) (y / 15) * (2 : ZMod 7) ^ gap3 x y := by
  let j : Fin 4 := ⟨x / 15, hx⟩
  rw [sum_eq_single j]
  · change oneTerm (x / 15) (slot l (x / 15)) x y = _
    by_cases e : slot l (x / 15) = 12
    · simp [oneTerm, arc, e, show 12 / 3 ≠ y / 15 by omega]
    rw [oneTerm, ite_eq_right e, entryAt, arc]
    by_cases hit : slot l (x / 15) / 3 = y / 15
    · simp [hit]
    simp [hit, Ne.symm hit]
  · intro i _ ne
    have a : x / 15 ≠ i.val := fun e => ne (Fin.ext e.symm)
    simp [oneTerm, entryAt, a]
  simp

private theorem outside (c : Candidate A)
    (h : sparse c.n) (ho : Odd k) (row : IsRow k A)
    (i j : Fin 11) :
    fromSite c.e c.x A i * star (fromSite c.e c.x A j) =
      c.H (valueAt c.n c.ticket (atTime c.p i).val / 15) /
      c.H (valueAt c.n c.ticket (atTime c.p j).val / 15) *
      c.w ^ gap3 (valueAt c.n c.ticket (atTime c.p i).val)
        (valueAt c.n c.ticket (atTime c.p j).val) := by
  have a := sparse_tone c h (atTime c.p i)
  have b := sparse_tone c h (atTime c.p j)
  let u := valueAt c.n c.ticket (atTime c.p i).val
  let v := valueAt c.n c.ticket (atTime c.p j).val
  have prod : c.w ^ gap3 u v * c.w ^ (v % 3) = c.w ^ (u % 3) := by
    rw [← pow_add, ← mod_power c.third, show (gap3 u v + v % 3) % 3 = u % 3 by
      unfold gap3; omega]
  have nz := letter_ne_zero ((by decide : Odd 15).mul ho).pos.ne'
    (c.member (.inl h) row (c.class_lt (.inl h) (atTime c.p j)))
  have e : fromSite c.e c.x A i =
      c.H (u / 15) / c.H (v / 15) * c.w ^ gap3 u v * fromSite c.e c.x A j := by
    rw [c.at_time i, c.at_time j]
    change c.H (u / 15) * c.z ^ (tone u).val * c.w ^ (u % 3) = _ *
      (c.H (v / 15) * c.z ^ (tone v).val * c.w ^ (v % 3))
    rw [a, b, pow_zero, mul_one, mul_one, mul_mul_mul_comm (_ / _),
      div_mul_cancel₀ _ nz, prod]
  have unit : fromSite c.e c.x A j * star (fromSite c.e c.x A j) = 1 := by
    change A _ * star (A _) = 1
    rw [star_eq_inv ho.pos.ne' (row _), mul_inv_cancel₀ (letter_ne_zero ho.pos.ne' (row _))]
  rw [e, mul_assoc, unit, mul_one]

theorem Candidate.exterior [Fintype G] (c : Candidate A)
    (h : sparse c.n) (ho : Odd k) (row : IsRow k A)
    (hq : q ∈ roots (15 * k)) (far : q ^ 15 ≠ 1) (hz : IsPrimitiveRoot z 5)
    (forced : Bool) (anchor : forced = true → 1 < classes c.n ∧ q = c.H 0 / c.H 1) :
    ∃ l ∈ routes (classes c.n) forced, ∃ d : Fin 3, c.item.exterior l =
      bundle (fun s => 2 ^ d.val * outward A c.e q z c.w mask s) := by
  obtain ⟨l, listed, d, eq⟩ :=
    listed_colours (c.bases (.inl h) ho row) hq far hz c.third forced anchor
  refine ⟨l, listed, d, ?_⟩
  rw [pack]
  apply congrArg bundle
  funext s
  simp only [source_val, outward, form_clock A c.clock c.x _ far hz c.third]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have a := c.class_lt (.inl h) (atTime c.p i)
  have b := c.class_lt (.inl h) (atTime c.p (i + lag s))
  rw [term_sum _ _ _ (a.trans_le (classes_small _)) (b.trans_le (classes_small _)),
    eq _ _ a b, outside c h ho row, evaluate_times
    (letter_ne_zero ((by decide : Odd 15).mul ho).pos.ne' hq) hz c.third, mul_assoc]

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
