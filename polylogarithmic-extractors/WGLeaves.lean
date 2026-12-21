module

public import WalshRank

/-! # Equality, rectangle, and comparison leaves -/

public section
noncomputable section
open Classical
namespace WalshRank.Gates

private theorem leaf_of_tests {n m : ℕ} (p : Word n → Word n → Prop)
    (u v : Fin m → Word n → ℕ)
    (h : ∀ x y, (∑ i, if u i x = v i y then (1 : ℝ) else 0) = if p x y then 1 else 0) :
    Leaf m (fun x y => phase (p x y)) := by
  refine ⟨?_, m, le_rfl, u, v, ?_⟩
  · intro x y
    by_cases hp : p x y <;> simp [phase, hp]
  · intro x y
    rw [h x y]
    by_cases hp : p x y <;> norm_num [phase, hp]

private theorem single_test_leaf {n : ℕ} (p : Word n → Word n → Prop)
    (u v : Word n → ℕ) (h : ∀ x y, u x = v y ↔ p x y) :
    Leaf 1 (fun x y => phase (p x y)) := by
  apply leaf_of_tests p (fun _ => u) (fun _ => v)
  intro x y
  simp [h x y]

private def labelRange {n : ℕ} {α : Type} (u v : Word n → α) : Finset α :=
  Finset.univ.image (Sum.elim u v)

private def labelInRange {n : ℕ} {α : Type} (u v : Word n → α)
    (z : Word n ⊕ Word n) : labelRange u v :=
  ⟨Sum.elim u v z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩⟩

/-- Equality of arbitrary labels is represented by one equality test on natural numbers. -/
theorem equality_leaf : EqualityLeaf := by
  intro n α u v
  let e := (labelRange u v).equivFin
  apply single_test_leaf (fun x y => u x = v y)
    (fun x => (e (labelInRange u v (.inl x))).val)
    (fun y => (e (labelInRange u v (.inr y))).val)
  intro x y
  rw [← Fin.ext_iff, e.apply_eq_iff_eq, Subtype.ext_iff]
  rfl

-- Inactive labels use 1 on the left and 0 on the right. Active labels start at 2.
private def maskedLabel (side : Bool) (active : Prop) (label : ℕ) : ℕ :=
  if active then label + 2 else side.toNat

private theorem maskedLabel_eq (p q : Prop) (a b : ℕ) :
    maskedLabel true p a = maskedLabel false q b ↔ p ∧ q ∧ a = b := by
  by_cases hp : p <;> by_cases hq : q <;> simp [maskedLabel, hp, hq]

/-- Membership in a rectangle is represented by one equality test. -/
theorem rectangle_leaf : RectangleLeaf := by
  intro n a b
  apply single_test_leaf (fun x y => a x ∧ b y)
    (fun x => maskedLabel true (a x) 0) (fun y => maskedLabel false (b y) 0)
  intro x y
  simpa using maskedLabel_eq (a x) (b y) 0 0

-- The first test compares low bits with equal higher prefixes. Recursion drops
-- the low bit, yielding a test for each of the remaining positions.
private def strictLabel (side : Bool) : (k : ℕ) → Fin k → ℕ → ℕ
  | 0 => fun i => Fin.elim0 i
  | k + 1 => Fin.cons (fun a => maskedLabel side (a % 2 = side.toNat) (a / 2))
      (fun i a => strictLabel side k i (a / 2))

private theorem strictLabel_sum (k a b : ℕ) (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (∑ i : Fin k, if strictLabel true k i a = strictLabel false k i b then (1 : ℝ) else 0) =
      if b < a then 1 else 0 := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    have hn : ¬ b < a := by omega
    simp [hn]
  | succ k ih =>
    rw [pow_succ] at ha hb
    rw [Fin.sum_univ_succ]
    simp only [strictLabel, Fin.cons_zero, Fin.cons_succ, maskedLabel_eq, Bool.toNat_true,
      Bool.toNat_false]
    rw [ih (a / 2) (b / 2) (by omega) (by omega)]
    have hlt : b < a ↔ b / 2 < a / 2 ∨ a % 2 = 1 ∧ b % 2 = 0 ∧ a / 2 = b / 2 := by omega
    by_cases hhigh : b / 2 < a / 2
    · have hbit : ¬ (a % 2 = 1 ∧ b % 2 = 0 ∧ a / 2 = b / 2) := by omega
      simp [hhigh, hbit, hlt]
    · simp [hhigh, hlt]

/-- Tag columns before rows so that the first differing bit also handles ties. -/
theorem comparison_leaf : ComparisonLeaf := by
  intro n u v
  let rows (x : Word n) := toLex (u x, (1 : ℕ))
  let cols (y : Word n) := toLex (v y, (0 : ℕ))
  let e := ((labelRange rows cols).orderIsoOfFin rfl).symm
  let code (z : Word n ⊕ Word n) : ℕ := (e (labelInRange rows cols z)).val
  have hcard {α : Type} (rows cols : Word n → α) : (labelRange rows cols).card ≤ 2 ^ (n + 1) := by
    unfold labelRange
    calc
      _ ≤ (Finset.univ : Finset (Word n ⊕ Word n)).card := Finset.card_image_le
      _ = 2 ^ (n + 1) := by
        simp [Word, Fintype.card_sum, ZMod.card, pow_succ, Nat.mul_two]
  have hbound (z : Word n ⊕ Word n) : code z < 2 ^ (n + 1) :=
    (e (labelInRange rows cols z)).isLt.trans_le (hcard rows cols)
  apply leaf_of_tests (fun x y => u x ≥ v y)
    (fun i x => strictLabel true (n + 1) i (code (.inl x)))
    (fun i y => strictLabel false (n + 1) i (code (.inr y)))
  intro x y
  have hlt : code (.inr y) < code (.inl x) ↔ cols y < rows x := e.lt_iff_lt
  rw [strictLabel_sum _ _ _ (hbound _) (hbound _)]
  simp only [hlt]
  simp [cols, rows, Prod.Lex.lt_iff, le_iff_lt_or_eq, ge_iff_le]

end WalshRank.Gates
