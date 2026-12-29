module

public import Cyc22EraseWideTrace
public import Cyc22EraseNarrowSizes
public import Cyc22EraseFirstData

public section

/- Integral lines on the fourteen literal marks, in uncentered keys.
   Both physical bits of w have been multiplied by 11. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical

export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide (Packet)
/-- Residue modulo eleven of a grid coordinate. -/
@[expose] def key (j : G) : Axis := j.val

/-- Difference of point masses at the two holes scaled by one minus the key. -/
@[expose] def tau (i : Index) (x : Axis) : Packet :=
  First.dot ((1-x)*(holes i).1) - First.dot ((1-x)*(holes i).2)

/-- Sum of translated origin-minus-key masses over the narrow middle set. -/
@[expose] def total (i : Index) (y : Axis) : Packet := fun t =>
  ∑ x ∈ M i, First.shift ((1-x)*y) (First.dot 0 - First.dot x) t

/-- Hole differences on the middle set balanced by their negative sum at zero. -/
@[expose] def leftShort (i : Index) (x : Axis) : Packet := fun t =>
  (if x ∈ M i then tau i x t else 0) - if x = 0 then ∑ y ∈ M i, tau i y t else 0

/-- Opposite multiples of the origin mass at keys zero and one. -/
@[expose] def rightShort (y : Axis) : Packet := fun t =>
  if y = 0 then 11 * First.dot 0 t else if y = 1 then -11 * First.dot 0 t else 0

/-- Narrow left packets split between parity layers using the hole difference. -/
@[expose] def left (i : Index) (k : G) : Packet :=
  if k.val % 2 = 1 then leftShort i (key k) else tau i (key k) - leftShort i (key k)

/-- Narrow right packets with an even-layer correction relative to the first hole. -/
@[expose] def right (i : Index) (k : G) : Packet := fun t =>
  let y := key k
  if k.val % 2 = 1 then rightShort y t
  else 2 * First.shift (-y) (total i y - total i (holes i).1) t - rightShort y t

/-- Support and transform flatness conditions at a narrow grid position. -/
@[expose] def At (i : Index) (k : G) : Prop :=
  (First.flat (left i k) ↔ k ∉ A i) ∧
  (First.flat (right i k) ↔ k ∉ V i) ∧
  (First.flat (First.out (left i) k) ↔ k ∈ V i) ∧
  (First.flat (First.out (right i) k) ↔ k ∈ A i)

instance (i : Index) (k : G) : Decidable (At i k) := by unfold At; infer_instance

/-- Character evaluations of the narrow left packets. -/
@[expose] def h (i : Index) (q : ℂ) := First.row q (left i)
/-- Character evaluations of the narrow right packets. -/
@[expose] def w (i : Index) (q : ℂ) := First.row q (right i)

theorem lines {q : ℂ} (hq : IsPrimitiveRoot q 22) (i : Index) (mark : ∀ k, At i k) :
    Lines q (A i) (V i) (h i q) (w i q) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro k
    change First.value q (left i k) ≠ 0 ↔ k ∈ A i
    exact (not_congr ((First.value_zero hq _).trans (mark k).1)).trans not_not
  · intro k
    change First.value q (right i k) ≠ 0 ↔ k ∈ V i
    exact (not_congr ((First.value_zero hq _).trans (mark k).2.1)).trans not_not
  · intro k
    unfold h
    rw [← First.original_output hq,Finset.mem_compl]
    exact not_congr ((First.value_zero hq _).trans (mark k).2.2.1)
  · intro k
    unfold w
    rw [← First.original_output hq,Finset.mem_compl]
    exact not_congr ((First.value_zero hq _).trans (mark k).2.2.2)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
