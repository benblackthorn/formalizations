module

public import ConductorDescent.Interval.LastTelescope
import ConductorDescent.Interval.LastProjection
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Test

/-!
# The two decompositions at each order

Only a single possibility at order twenty-four has no
full projected seven. The other three consist of a
constant background and either two or three batches.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
variable {k q r i : ℕ} {X : Multiset ℂ} {L : List ℕ}

/-- A constant background and j batches of length q. -/
@[expose]
def Regular (i q j : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ Y : Multiset ℂ, Y.card = j ∧ Y.prod = 1 ∧ AllLetters 7 Y ∧
    X.map (· ^ 143) = i • seven + q • Y

/-- The exceptional low-support pattern has four batches. -/
@[expose]
def Thin (X : Multiset ℂ) : Prop :=
  ∃ Y Z : Multiset ℂ, Y.card = 1 ∧ Z.card = 3 ∧ X.map (· ^ 143) = 11 • Y + 13 • Z

private theorem choices (hk : k ≠ 0) (pack : Packing k X L) (rule : ∀ q ∈ L, q ∣ 1001)
    (letters : AllLetters 1001 X) (tel : X.prod = 1) :
    (X.card = 50 → Regular 4 11 2 X ∨ Thin X) ∧
    (X.card = 54 → Regular 4 13 2 X ∨ Regular 3 11 3 X) := by
  obtain ⟨j, Y, Z, eq⟩ := project hk pack rule letters
  obtain ⟨left, right⟩ := project_letters letters eq
  have size := project_size eq
  constructor
  · intro n
    have options : (j = 4 ∧ Y.card = 2 ∧ Z.card = 0) ∨
        (j = 0 ∧ Y.card = 1 ∧ Z.card = 3) := by
      rcases show Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 by omega with
        h | h | h | h <;> omega
    rcases options with ⟨rfl, y, z⟩ | ⟨rfl, y, z⟩
    · rw [Multiset.card_eq_zero.mp z, smul_zero, add_zero] at eq
      exact .inl ⟨Y, y, batch_prod (by decide) tel left eq, left, eq⟩
    rw [zero_smul, zero_add] at eq
    exact .inr ⟨Y, Z, y, z, eq⟩
  intro n
  have options : (j = 4 ∧ Y.card = 0 ∧ Z.card = 2) ∨
      (j = 3 ∧ Y.card = 3 ∧ Z.card = 0) := by
    rcases show Z.card = 0 ∨ Z.card = 1 ∨ Z.card = 2 ∨ Z.card = 3 ∨ Z.card = 4 by omega with
      h | h | h | h | h <;> omega
  rcases options with ⟨rfl, y, z⟩ | ⟨rfl, y, z⟩
  · rw [Multiset.card_eq_zero.mp y, smul_zero, add_zero] at eq
    exact .inl ⟨Z, z, batch_prod (by decide) tel right eq, right, eq⟩
  rw [Multiset.card_eq_zero.mp z, smul_zero, add_zero] at eq
  exact .inr ⟨Y, y, batch_prod (by decide) tel left eq, left, eq⟩

theorem batches (ko : Odd k) (least : 7 = k.minFac)
    (n : Fintype.card G = 24 ∨ Fintype.card G = 26)
    (pair : (A, B) ∈ legendrePairs k G) (l : Triple k q A) (s : Triple k r B)
    (a : IsRow 1001 A) (b : IsRow 1001 B) {t : G} (ne : t ≠ 1) :
    (Fintype.card G = 24 → Regular 4 11 2 (rowBag (correctedList A B t)) ∨
      Thin (rowBag (correctedList A B t))) ∧
    (Fintype.card G = 26 → Regular 4 13 2 (rowBag (correctedList A B t)) ∨
      Regular 3 11 3 (rowBag (correctedList A B t))) := by
  obtain ⟨L, pack, rule⟩ := packing ko least n pair l s ne
  have h := choices ko.pos.ne' pack rule (letters_rowBag _ (corrected_row (P := (A, B)) a b t))
    (telescope_corrected a b t)
  have := corrected_length A B t
  exact ⟨fun n => h.1 (by omega), fun n => h.2 (by omega)⟩

end ConductorDescent.Interval.Last
