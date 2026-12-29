module

public import BHInversionBorderStatement
import BHInversionLabels
import BHInversionPair
import BHT10InversionComparison

public section

noncomputable section

namespace BHInversionBorder

open BHT10Inversion (Axis seed tone)
open BHT10.Fourier (mark mark_zero mark_conj)
open scoped ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

theorem dephase (p : ℕ) [Fact p.Prime] : normalized p := by
  have zero : tone (0 : ZMod p) = 1 := mark_zero p
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, i⟩
    cases b <;> simp [seed, zero]
  · intro j
    simp [seed, zero]
  · intro x
    simp [seed]

variable [NeZero (p - 1)] {g : (ZMod p)ˣ}

private theorem entrywise (h : orderOf g = p - 1) (R C : Positions p ≃ Axis p)
    (slots : ∀ b, R (b, none) = (b, 0) ∧ C (b, none) = (b, 0))
    (rows : ∀ r, R (false, some r) = (false, label g (-r)) ∧
      R (true, some r) = (true, -label g r))
    (cols : ∀ b c, C (b, some c) = (b, label g c)) :
    border (sequence g) = (seed p).submatrix R C := by
  have zero : tone (0 : ZMod p) = 1 := mark_zero p
  have top (r c : Cycle p) :
      sequence g (c - r) = tone (label g (-r) * label g c) := by
    rw [sequence, sub_eq_add_neg, add_comm, label_add h]
  have bottom (r c : Cycle p) :
      conj (sequence g (r - c)) = tone (-label g r * (label g c)⁻¹) := by
    change conj (mark (label g (r - c))) = mark _
    rw [mark_conj, sub_eq_add_neg, label_add h, label_neg h, neg_mul]
  apply Matrix.ext
  rintro ⟨b, i⟩ ⟨d, j⟩
  cases i <;> cases j <;> cases b <;> cases d <;>
    simp [border, fun s => (slots s).1, fun s => (slots s).2, cols, fun s => (rows s).1,
      fun s => (rows s).2, seed, top, ↓bottom, zero]

private theorem relabel (h : orderOf g = p - 1) : identifies g := by
  let e : Option (Cycle p) ≃ ZMod p :=
    (Equiv.optionCongr ((powers h).trans unitsEquivNeZero)).trans (Equiv.optionSubtypeNe 0)
  let R : Positions p ≃ Axis p := Equiv.prodCongrRight fun b =>
    if b then e.trans (Equiv.neg (ZMod p))
    else (Equiv.optionCongr (Equiv.neg (Cycle p))).trans e
  let C : Positions p ≃ Axis p := Equiv.prodCongrRight fun _ => e
  have slots (b : Bool) : R (b, none) = (b, 0) ∧ C (b, none) = (b, 0) := by
    cases b
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      change (true, -(0 : ZMod p)) = (true, 0)
      rw [neg_zero]
  have rows (r : Cycle p) : R (false, some r) = (false, label g (-r)) ∧
      R (true, some r) = (true, -label g r) := ⟨rfl, rfl⟩
  have cols (b : Bool) (c : Cycle p) : C (b, some c) = (b, label g c) := rfl
  exact ⟨R, C, slots, rows, cols, entrywise h R C slots rows cols⟩

theorem answer : claim := by
  intro p hp ge
  let : NeZero (p - 1) := ⟨by omega⟩
  have proof := BHT10Inversion.comparison p ge
  have rows := proof.2.2.2.1
  rw [← proof.1] at rows
  refine ⟨⟨proof.2.1, ?_, ?_⟩, dephase p, proof.2.2.1, generator p, ?_⟩
  · exact fun i => (rows i i).trans (ite_eq_left rfl)
  · exact fun i k ne => (rows i k).trans (ite_eq_right ne)
  · exact fun _ h => repeated h (relabel h)

end BHInversionBorder
end
