module

public import Cyc22EraseWideTrace
public import Cyc22EraseTripleSizes
public import Cyc22EraseFirstData

public section

/- Integral signed dyad cross products and the two Cramer solves.
   The four actual supports are checked without importing a classification. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
open scoped BigOperators Classical

export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide (Packet)
open First (dot shift)

/-- Difference of point masses at the two dyad dot products. -/
@[expose] def cross (p : Dyad) (x y : Axis) : Packet :=
  dot (p.1*x + p.2*y) - dot (p.1*y + p.2*x)

/-- Cross difference of the remaining positions at each of the three triad keys. -/
@[expose] def seed (p : Dyad) (t : Triad) (x : Axis) : Packet :=
  if x = t.1 then cross p t.2.1 t.2.2
  else if x = t.2.1 then cross p t.2.2 t.1
  else if x = t.2.2 then cross p t.1 t.2.1
  else 0

/-- Cyclic sum of three translates of the signed cross differences. -/
@[expose] def keyWave (p : Dyad) (t : Triad) (x : Axis) : Packet :=
  shift (x*t.1) (cross p t.2.1 t.2.2) +
    shift (x*t.2.1) (cross p t.2.2 t.1) +
    shift (x*t.2.2) (cross p t.1 t.2.1)

/-- Key wave of the first dyad and first triad. -/
@[expose] def U (i : Index) (x : Axis) : Packet := keyWave (P i) (I i) x
/-- Reflected key wave of the negated second dyad and second triad. -/
@[expose] def T (i : Index) (x : Axis) : Packet := keyWave (-(Q i).1,-(Q i).2) (J i) (-x)

/-- Two by two determinant acting by a difference of packet translations. -/
@[expose] def detTimes (p : Dyad) (x y : Axis) (z : Packet) : Packet :=
  shift (x*p.1 + y*p.2) z - shift (x*p.2 + y*p.1) z

/-- Negative sum of shifted packets on the middle set. -/
@[expose] def needed (i : Index) (z : Axis → Packet) (x : Axis) : Packet := fun t =>
  -(∑ m ∈ M i, shift (x*m) (z m) t)

/-- Two-coordinate Cramer formula with determinant scaling on the middle set. -/
@[expose] def cramer (i : Index) (z : Axis → Packet) (p : Dyad) (x y k : Axis) : Packet :=
  if k = p.1 then
    shift (y*p.2) (needed i z x) - shift (x*p.2) (needed i z y)
  else if k = p.2 then
    shift (x*p.1) (needed i z y) - shift (y*p.1) (needed i z x)
  else if k ∈ M i then detTimes p x y (z k)
  else 0

/-- Triple left solution from the first dyad and first two odd column keys. -/
@[expose] def a (i : Index) (k : Axis) : Packet :=
  cramer i (T i) (P i) (I i).1 (I i).2.1 k

/-- Triple right solution from the second dyad and negated column holes. -/
@[expose] def b (i : Index) (k : Axis) : Packet :=
  cramer i (U i) (Q i) (-(J i).1) (-(J i).2.1) k

/-- Eleven times the second determinant applied to the first seed. -/
@[expose] def shortVector (i : Index) (j : Axis) : Packet := fun t =>
  11 * detTimes (Q i) (-(J i).1) (-(J i).2.1) (seed (P i) (I i) j) t

/-- Left triple packets with the odd part subtracted from the determinant on even keys. -/
@[expose] def left (i : Index) (k : G) : Packet :=
  let x : Axis := k.val
  if k.val % 2 = 1 then a i x
  else detTimes (P i) (I i).1 (I i).2.1 (T i x) - a i x

/-- Right triple packets with doubled shifted sums on the even keys. -/
@[expose] def right (i : Index) (k : G) : Packet := fun t =>
  let y : Axis := k.val
  if k.val % 2 = 1 then shortVector i y t
  else 2 * (∑ x ∈ (pair (Q i) ∪ M i), shift (-(x*y)) (b i x) t) - shortVector i y t

/-- Four support and transform flatness tests at a triple position. -/
@[expose] def At (i : Index) (k : G) : Prop :=
  (First.flat (left i k) ↔ k ∉ A i) ∧
  (First.flat (right i k) ↔ k ∉ V i) ∧
  (First.flat (First.out (left i) k) ↔ k ∈ V i) ∧
  (First.flat (First.out (right i) k) ↔ k ∈ A i)

instance (i : Index) (k : G) : Decidable (At i k) := by unfold At; infer_instance

/-- Character evaluations of the left triple packets. -/
@[expose] def h (i : Index) (q : ℂ) := First.row q (left i)
/-- Character evaluations of the right triple packets. -/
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

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
end
