module

public import Cyc22EraseFiveSizes
public import Cyc22EraseWideTrace

public section

/- The two null vectors are signed four by five cofactors, not a spectral rank test.
   RHS on each indicated key is +11 times the opposite null vector. The omitted
   fifth equation at the final shared key is tested by At on the original slots. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
open scoped BigOperators Classical
export Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide (Packet)
open First (dot shift)
open Wide (twice eleven detTimes)

/-- Four-term expansion of a determinant acting by translations on a packet. -/
@[expose] def fourTimes (p : Quad) (x y z t : Axis) (v : Packet) : Packet :=
  shift (x*p.1) (detTimes (p.2.1,p.2.2.1,p.2.2.2) y z t v) -
  shift (x*p.2.1) (detTimes (p.1,p.2.2.1,p.2.2.2) y z t v) +
  shift (x*p.2.2.1) (detTimes (p.1,p.2.1,p.2.2.2) y z t v) -
  shift (x*p.2.2.2) (detTimes (p.1,p.2.1,p.2.2.1) y z t v)

/-- Packet seed from the signed four-coordinate minors of a quintuple. -/
@[expose] def seed (p : Quad) (t : Quint) (j : Axis) : Packet :=
  if j = t.1 then fourTimes p t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (dot 0)
  else if j = t.2.1 then -(fourTimes p t.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 (dot 0))
  else if j = t.2.2.1 then fourTimes p t.1 t.2.1 t.2.2.2.1 t.2.2.2.2 (dot 0)
  else if j = t.2.2.2.1 then -(fourTimes p t.1 t.2.1 t.2.2.1 t.2.2.2.2 (dot 0))
  else if j = t.2.2.2.2 then fourTimes p t.1 t.2.1 t.2.2.1 t.2.2.2.1 (dot 0)
  else 0

/-- Seed formed from the P and I coordinates. -/
@[expose] def z₀ (i : Index) : Axis → Packet := seed (P i) (I i)
/-- Seed formed from negated Q coordinates and the J quintuple. -/
@[expose] def r₀ (i : Index) : Axis → Packet :=
  seed (-(Q i).1,-(Q i).2.1,-(Q i).2.2.1,-(Q i).2.2.2) (J i)

/-- Sum of translated second seeds over the five J residues. -/
@[expose] def T (i : Index) (x : Axis) : Packet := fun t =>
  ∑ j ∈ quint (J i), shift (-(x*j)) (r₀ i j) t

/-- Elevenfold multiple of the second seed in the first system. -/
@[expose] def rhsA (i : Index) (j : Axis) : Packet := eleven (r₀ i j)
/-- Elevenfold multiple of the first seed in the second system. -/
@[expose] def rhsB (i : Index) (j : Axis) : Packet := eleven (z₀ i j)

/-- Alternating sum of three-coordinate determinant actions on four inputs. -/
@[expose] def adj (p : Wide.Triad) (x y z w : Axis) (r s t u : Packet) : Packet :=
  detTimes p y z w r - detTimes p x z w s + detTimes p x y w t - detTimes p x y z u

/-- Coordinatewise adjugate formula on a prescribed quadruple. -/
@[expose] def solve (p : Quad) (x y z w : Axis) (r s t u : Packet) (k : Axis) : Packet :=
  if k = p.1 then adj (p.2.1,p.2.2.1,p.2.2.2) x y z w r s t u
  else if k = p.2.1 then -(adj (p.1,p.2.2.1,p.2.2.2) x y z w r s t u)
  else if k = p.2.2.1 then adj (p.1,p.2.1,p.2.2.2) x y z w r s t u
  else if k = p.2.2.2 then -(adj (p.1,p.2.1,p.2.2.1) x y z w r s t u)
  else 0

/-- First adjugate solution on the P coordinates. -/
@[expose] def a (i : Index) : Axis → Packet :=
  solve (P i) (I i).1 (I i).2.1 (I i).2.2.1 (I i).2.2.2.1
    (rhsA i (I i).1) (rhsA i (I i).2.1) (rhsA i (I i).2.2.1) (rhsA i (I i).2.2.2.1)

/-- Second adjugate solution on Q with negated J residues. -/
@[expose] def b (i : Index) : Axis → Packet :=
  solve (Q i) (-(J i).1) (-(J i).2.1) (-(J i).2.2.1) (-(J i).2.2.2.1)
    (rhsB i (J i).1) (rhsB i (J i).2.1) (rhsB i (J i).2.2.1) (rhsB i (J i).2.2.2.1)

/-- Short packet vector built from the Q determinant and the first seed. -/
@[expose] def shortVector (i : Index) (j : Axis) : Packet :=
  eleven (fourTimes (Q i) (-(J i).1) (-(J i).2.1) (-(J i).2.2.1) (-(J i).2.2.2.1)
    (z₀ i j))

/-- Left vector using the first solution on the odd layer. -/
@[expose] def left (i : Index) (k : G) : Packet :=
  let x : Axis := k.val
  if k.val % 2 = 1 then a i x
  else Wide.twice (fourTimes (P i) (I i).1 (I i).2.1 (I i).2.2.1 (I i).2.2.2.1 (T i x)) - a i x

/-- Right vector using the short packets on the odd layer. -/
@[expose] def right (i : Index) (k : G) : Packet := fun t =>
  let y : Axis := k.val
  if k.val % 2 = 1 then shortVector i y t
  else (∑ x ∈ quad (Q i), shift (-(x*y)) (b i x) t) - shortVector i y t

/-- Support and frequency flatness tests at one of the twenty-two positions. -/
@[expose] def At (i : Index) (k : G) : Prop :=
  (First.flat (left i k) ↔ k ∉ A i) ∧
  (First.flat (right i k) ↔ k ∉ V i) ∧
  (First.flat (First.out (left i) k) ↔ k ∈ V i) ∧
  (First.flat (First.out (right i) k) ↔ k ∈ A i)

/-- Character values of the left packet vector. -/
@[expose] def h (i : Index) (q : ℂ) := First.row q (left i)
/-- Character values of the right packet vector. -/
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

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Five
end
