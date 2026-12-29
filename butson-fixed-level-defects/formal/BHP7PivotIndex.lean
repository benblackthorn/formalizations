module

import BHP7OcticJoint

public import BHP7SixPivotData
public import BHP7DigitReadout

public section

namespace Butson.EightGap.PivotIndex
open Butson.EightGap.SixPivotData

open Butson.EightGap.Spin renaming Cell → SixCell
open Butson.EightGap.Spin renaming Slot → JointCell
/-- Column position tagged as pivot or free. -/
abbrev Pick (r d : ℕ) := Fin r ⊕ Fin d

/-- No ordinal is coerced to a cyclic type. Division is used on Fin 36 only. -/
@[expose] def cellOf : Fin 36 ≃ SixCell where
  toFun n := (⟨n.val / 6, by omega⟩, ⟨n.val - 6*(n.val / 6), by omega⟩)
  invFun p := ⟨6*p.1.val+p.2.val, by omega⟩
  left_inv := by
    intro n
    apply Fin.ext
    change 6*(n.val / 6) + (n.val - 6*(n.val / 6)) = n.val
    omega
  right_inv := by
    intro p
    obtain ⟨i,j⟩ := p
    apply Prod.ext
    · apply Fin.ext
      change (6*i.val + j.val) / 6 = i.val
      omega
    · apply Fin.ext
      change 6*i.val + j.val - 6*((6*i.val + j.val) / 6) = j.val
      omega

open Butson.EightGap.Spin.Octic renaming totient_eight → four

/-- Split a joint row ordinal into its quotient and remainder on division by four. -/
@[expose] def radix : Fin 144 ≃ Fin 36 × Fin (Nat.totient 8) where
  toFun n := (⟨n.val / 4, by omega⟩, ⟨n.val - 4*(n.val / 4), by rw [four]; omega⟩)
  invFun p := ⟨4*p.1.val+p.2.val, by
    have hj := lt_of_lt_of_eq p.2.isLt four
    omega⟩
  left_inv := by
    intro n
    apply Fin.ext
    change 4*(n.val / 4) + (n.val - 4*(n.val / 4)) = n.val
    omega
  right_inv := by
    intro p
    obtain ⟨i,j⟩ := p
    have hj := lt_of_lt_of_eq j.isLt four
    apply Prod.ext
    · apply Fin.ext
      change (4*i.val + j.val) / 4 = i.val
      omega
    · apply Fin.ext
      change 4*i.val + j.val - 4*((4*i.val + j.val) / 4) = j.val
      omega

/-- Decode the 144 joint rows into a cell and a coefficient degree. -/
@[expose] def jointOf : Fin 144 ≃ JointCell :=
  radix.trans (Equiv.prodCongr cellOf (Equiv.refl _))

/-- An out-of-array read returns the exclusive upper bound, so cannot pass. -/
@[expose] def raw (a : Array ℕ) (k cap : ℕ) : ℕ := (a[k]?).getD cap

variable {D : Data} {m r d : ℕ}

/-- Read a column ordinal from the pivot or free list, using 36 for missing entries. -/
@[expose] def col (D : Data) : Pick r d → ℕ
  | .inl i => raw D.colP i.val 36
  | .inr j => raw D.free j.val 36

/-- Read the selected row ordinal with the row count as an out-of-bounds value. -/
@[expose] def row (D : Data) (m : ℕ) (i : Fin r) : ℕ := raw D.rowP i.val m

/-- Find the first occurrence of a physical column in the tagged ordering. -/
@[expose] def locate (D : Data) (r d c : ℕ) : Option (Pick r d) :=
  ((List.finRange r).map (fun i => (Sum.inl i : Pick r d)) ++
   (List.finRange d).map (fun i => (Sum.inr i : Pick r d))).find?
    (fun a => col D a == c)

/-- Match matrix dimensions, rank, nullity and index-list lengths. -/
@[expose] def header (D : Data) (m r d : ℕ) : Prop :=
  D.rows = m ∧ D.cols = 36 ∧ D.rank = r ∧ D.nullity = d ∧ r+d = 36 ∧
    D.rowP.size = r ∧ D.colP.size = r ∧ D.free.size = d

/-- The column is in range and lookup recovers its original tagged position. -/
@[expose] def returns (D : Data) (a : Pick r d) : Prop :=
  col D a < 36 ∧ locate D r d (col D a) = some a

/-- Check both directions of the tagged column ordering, not just its size. -/
@[expose] def Valid (D : Data) (m r d : ℕ) : Prop :=
  header D m r d ∧
  (∀ i : Fin r, row D m i < m) ∧
  (∀ i j : Fin r, row D m i = row D m j → i = j) ∧
  (∀ i : Fin r, returns D (Sum.inl i : Pick r d)) ∧
  (∀ j : Fin d, returns D (Sum.inr j : Pick r d)) ∧
  (∀ n : Fin 36, (locate D r d n.val).map (col D) = some n.val)

/-- Decide all finite bounds, uniqueness and coverage conditions for the pivot indices. -/
instance validDecidable (D : Data) (m r d : ℕ) : Decidable (Valid D m r d) := by
  unfold Valid header returns
  infer_instance

theorem Valid.back (h : Valid D m r d) (a : Pick r d) : returns D a := by
  cases a with
  | inl i => exact h.2.2.2.1 i
  | inr j => exact h.2.2.2.2.1 j

/-- Recover the value of an optional coordinate given that the search succeeded. -/
def extract {α : Type} : (x : Option α) → x ≠ none → α
  | none, h => False.elim (h rfl)
  | some a, _ => a

theorem extract_eq {α : Type} (x : Option α) (hx : x ≠ none) :
    x = some (extract x hx) := by
  cases x with
  | none => exact False.elim (hx rfl)
  | some a => rfl

theorem found (h : Valid D m r d) (n : Fin 36) :
    locate D r d n.val ≠ none := by
  intro bad
  have hh := h.2.2.2.2.2 n
  rw [bad] at hh
  cases hh

/-- Bijection between validated tagged positions and the 36 column ordinals. -/
@[expose] def columns (h : Valid D m r d) : Pick r d ≃ Fin 36 where
  toFun a := ⟨col D a, (h.back a).1⟩
  invFun n := extract (locate D r d n.val) (found h n)
  left_inv := by
    intro a
    have hh := extract_eq _ (found h ⟨col D a, (h.back a).1⟩)
    exact Option.some.inj (hh.symm.trans (h.back a).2)
  right_inv := by
    intro n
    apply Fin.ext
    have hh := h.2.2.2.2.2 n
    rw [extract_eq _ (found h n)] at hh
    exact Option.some.inj hh

/-- Decode a valid pivot and free ordering as a permutation of the physical cells. -/
@[expose] def e (h : Valid D m r d) : Pick r d ≃ SixCell := (columns h).trans cellOf

/-- Selected row cells of the 36-row single system. -/
@[expose] def single (h : Valid D 36 r d) (i : Fin r) : SixCell :=
  cellOf ⟨row D 36 i, h.2.1 i⟩

/-- Selected cells and degrees of the 144-row coefficient system. -/
@[expose] def joint (h : Valid D 144 r d) (i : Fin r) : JointCell :=
  jointOf ⟨row D 144 i, h.2.1 i⟩

end Butson.EightGap.PivotIndex
