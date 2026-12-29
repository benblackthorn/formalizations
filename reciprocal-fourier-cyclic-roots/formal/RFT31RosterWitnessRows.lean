module

import RFT31FurtherOffsets
public import RFT31PrintedCompactFullStatement
public import RFT31OrientStatement
import RFT31PrintedCompactFullConformance

/-! Concrete inputs for the literal and ninth-root parts of the printed roster.
All indices in this module start at zero. The ninth-root examples swap the
two strands, shift each by a different amount and reverse the second strand. -/

public section
noncomputable section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
namespace Examples

open NinthRoster NinthRoster.LaurentImages NinthRoster.CyclicFibre
open ThreePower.Circle.ShortWindow (point)
open RFT31.OriginalTernaryPremises.CompactLiteralRoster (compactRoster)

/-- The literal decoder receives an actual nontrivial cubic root. -/
theorem cubic : point 3 ^ 3 = 1 ∧ point 3 ≠ 1 := by
  have h : IsPrimitiveRoot (point 3) 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
  exact ⟨h.pow_eq_one, h.ne_one (by decide)⟩

/-- The phase root for the ninth-root reader images. -/
theorem ninth : IsPrimitiveRoot (point 9) 9 :=
  Complex.isPrimitiveRoot_exp 9 (by decide)

open Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
  renaming root26 → frequency

/-- Both shores of the first literal row of length 26. -/
theorem literal_shores :
    let r := compactRoster 29
    letI : NeZero r.n := ⟨r.nonzero⟩
    (candidates (RFT31.OriginalTernaryPremises.decoded r (point 3) false)).Finite ∧
    (candidates (RFT31.OriginalTernaryPremises.decoded r (point 3) true)).Finite := by
  have h := printed_compact_full_conforms.1.1 (point 3) cubic.1 cubic.2 29
  exact ⟨h false, h true⟩

/-- The two endpoints of the length-26 interval and the two adjacent rows. -/
theorem length_interval :
    (compactRoster 28).n ≠ 26 ∧ (compactRoster 29).n = 26 ∧
    (compactRoster 60).n = 26 ∧ (compactRoster 61).n ≠ 26 := by
  have h := printed_compact_full_exact_conformance.2.1.1
  exact ⟨mt (h 28).mp (by decide), (h 29).mpr (by decide),
    (h 60).mpr (by decide), mt (h 61).mp (by decide)⟩

/-- Read the two physical shores with the literal length equality as given. -/
abbrev physical (i : Fin 155) (h : (compactRoster i).n = 26) : Point :=
  fun b j => RFT31.OriginalTernaryPremises.decoded (compactRoster i) (point 3) b
    (cast (congrArg ZMod h.symm) j)

/-- The full fibre implication applies to key zero, at data position 30. -/
theorem physical_first :
    ∃ h : (compactRoster 29).n = 26,
      fixedRows (physical 29 h) ∧ schemes (point 26) (physical 29 h) := by
  obtain ⟨h, fixed, full⟩ :=
    printed_compact_full_conforms.2.1.2 0 (point 3) cubic.1 cubic.2
  exact ⟨h, fixed, full (by decide) (point 26) frequency⟩

/-- At the exceptional key nine, data position 39 still has both fixed rows. -/
theorem physical_exception :
    ∃ h : (compactRoster 38).n = 26, fixedRows (physical 38 h) := by
  obtain ⟨h, fixed, _⟩ :=
    printed_compact_full_conforms.2.1.2 9 (point 3) cubic.1 cubic.2
  exact ⟨h, fixed⟩

/-- A nonidentity reader move with unit time and phase multipliers. -/
@[expose] def move : Move := ⟨1, 1, true, id, fun b => if b then 1 else 2⟩

/-- An admissible image retains the original key and uses the reader convention. -/
private theorem reads (k : Index) : ReaderSame (key k) (rotated move (key k)) :=
  ⟨move, ⟨isUnit_one, isUnit_one⟩, rfl⟩

/-- The physical pair after the above reader move and time-zero normalization. -/
abbrev image (k : Index) : Point := decoded (rotated move (key k)) (point 9)

/-- The isolated input gives a concrete class on both sides of the label equivalence. -/
theorem isolated_label :
    ∃ e : NamedNine.ListedClasses ≃ Index,
      (∀ (x : NamedNine.ListedItem) (k : Index),
        e (Quot.mk NamedNine.readRelation x) = k ↔ ReaderSame (key k) x.val) ∧
      ∃ x : NamedNine.ListedItem, x.val = rotated move (key 48) ∧
        e (Quot.mk NamedNine.readRelation x) = 48 ∧ ReaderSame (key 48) x.val := by
  obtain ⟨e, he⟩ := printed_compact_full_conforms.1.2.1.2.1.1
  let x : NamedNine.ListedItem := ⟨rotated move (key 48), .rigid, reads 48⟩
  exact ⟨e, he, x, rfl, (he x 48).mpr (reads 48), reads 48⟩

/-- Each of the three named sources has a representative, including a primitive pair. -/
theorem source_labels :
    (∃ i, ReaderSame (ternary i) (key 0)) ∧
    (∃ p u, ReaderSame (specialization p u) (key 32)) ∧
    ReaderSame rigid (key 48) ∧
    (∀ b, ¬ Primitive (key 0 b)) ∧ (∀ b, Primitive (key 32 b)) := by
  have h := printed_compact_full_conforms.1.2.1.2.1.2
  exact ⟨(h 0).1.mpr (by decide), (h 32).2.1.mpr (by decide),
    (h 48).2.2.1.mpr rfl, fun b => mt ((h 0).2.2.2 b).mp (by decide),
    fun b => ((h 32).2.2.2 b).mpr (by decide)⟩

/-- The ternary, specialized and isolated keys all use the same two roots.
For key nine we check only the fixed-row conclusion on the compact component. -/
theorem reader_images :
    (fixedRows (image 0) ∧ schemes (point 26) (image 0)) ∧
    (fixedRows (image 32) ∧ schemes (point 26) (image 32)) ∧
    (fixedRows (image 48) ∧ schemes (point 26) (image 48)) ∧ fixedRows (image 9) := by
  have h (k : Index) :=
    printed_compact_full_conforms.1.2.1.2.2 k _ (reads k) (point 9) ninth
  have full (k : Index) (hk : (k.val < 32 ∧ k.val ≠ 9) ∨ 32 ≤ k.val) :
      fixedRows (image k) ∧ schemes (point 26) (image k) :=
    ⟨(h k).1, (h k).2 hk (point 26) frequency⟩
  exact ⟨full 0 (by decide), full 32 (by decide), full 48 (by decide), (h 9).1⟩

end Examples
end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
end
