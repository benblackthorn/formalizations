module

public import Cyc22EraseWideSizes
public import Cyc22EraseFirstData

public section

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Triple
  renaming triple → triad

/- Integer packets for the 3 by 4 null vectors, and both 3 by 3 solves.
   The original I∩J correction is in rhsA and rhsB, including both keys 5,6. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
open scoped BigOperators Classical
/-- Integer coefficient packet for the wide family. -/
abbrev Packet := First.Packet
open First (dot shift)

/-- Doubled coefficient array of a wide packet. -/
@[expose] def twice (p : Packet) : Packet := fun t => 2 * p t
/-- Elevenfold multiple of a wide packet. -/
@[expose] def eleven (p : Packet) : Packet := fun t => 11 * p t
/-- Two by two minor acting by the difference of two packet shifts. -/
@[expose] def minor (x y a b : Axis) (p : Packet) : Packet :=
  shift (x*a+y*b) p - shift (x*b+y*a) p

/-- Three by three determinant acting by translated two by two minors. -/
@[expose] def detTimes (p : Triad) (x y z : Axis) (v : Packet) : Packet :=
  shift (x*p.1) (minor y z p.2.1 p.2.2 v) +
    shift (x*p.2.1) (minor y z p.2.2 p.1 v) +
    shift (x*p.2.2) (minor y z p.1 p.2.1 v)

/-- Signed determinant packets at the four positions of a quadruple. -/
@[expose] def seed (p : Triad) (t : Quad) (j : Axis) : Packet :=
  if j = t.1 then detTimes p t.2.1 t.2.2.1 t.2.2.2 (dot 0)
  else if j = t.2.1 then -(detTimes p t.1 t.2.2.1 t.2.2.2 (dot 0))
  else if j = t.2.2.1 then detTimes p t.1 t.2.1 t.2.2.2 (dot 0)
  else if j = t.2.2.2 then -(detTimes p t.1 t.2.1 t.2.2.1 (dot 0))
  else 0

/-- Wide seed on the P triad and I quadruple. -/
@[expose] def z₀ (i : Index) : Axis → Packet := seed (P i) (I i)
/-- Wide seed on the negated Q triad and J quadruple. -/
@[expose] def r₀ (i : Index) : Axis → Packet :=
  seed (-(Q i).1,-(Q i).2.1,-(Q i).2.2) (J i)

/-- Sum of shifted first seeds over the I quadruple. -/
@[expose] def U (i : Index) (x : Axis) : Packet := fun t =>
  ∑ j ∈ quad (I i), shift (x*j) (z₀ i j) t

/-- Sum of backward shifts of second seeds over the J quadruple. -/
@[expose] def T (i : Index) (x : Axis) : Packet := fun t =>
  ∑ j ∈ quad (J i), shift (-(x*j)) (r₀ i j) t

/-- Scaled second seed less the doubled middle contribution to the first system. -/
@[expose] def rhsA (i : Index) (j : Axis) : Packet := fun t =>
  11 * r₀ i j t - 2 * ∑ x ∈ M, shift (j*x) (T i x) t

/-- Scaled first seed less the doubled middle contribution to the second system. -/
@[expose] def rhsB (i : Index) (j : Axis) : Packet := fun t =>
  11 * z₀ i j t - 2 * ∑ x ∈ M, shift (-(j*x)) (U i x) t

/-- Three minor contributions to an adjugate coordinate of the wide system. -/
@[expose] def adj (x y z : Axis) (r s t : Packet) (b c : Axis) : Packet :=
  minor y z b c r + minor z x b c s + minor x y b c t

/-- Adjugate solution on the triad with doubled determinant values on the middle pair. -/
@[expose] def solve (p : Triad) (x y z : Axis) (r s t : Packet) (g : Axis → Packet)
    (k : Axis) : Packet :=
  if k = p.1 then adj x y z r s t p.2.1 p.2.2
  else if k = p.2.1 then adj x y z r s t p.2.2 p.1
  else if k = p.2.2 then adj x y z r s t p.1 p.2.1
  else if k ∈ M then twice (detTimes p x y z (g k))
  else 0

/-- Wide left solution on P using the first three I coordinates. -/
@[expose] def a (i : Index) : Axis → Packet :=
  solve (P i) (I i).1 (I i).2.1 (I i).2.2.1
    (rhsA i (I i).1) (rhsA i (I i).2.1) (rhsA i (I i).2.2.1) (T i)

/-- Wide right solution on Q using the first three negated J coordinates. -/
@[expose] def b (i : Index) : Axis → Packet :=
  solve (Q i) (-(J i).1) (-(J i).2.1) (-(J i).2.2.1)
    (rhsB i (J i).1) (rhsB i (J i).2.1) (rhsB i (J i).2.2.1) (U i)

/-- Eleven times the wide Q determinant applied to the first seed. -/
@[expose] def shortVector (i : Index) (j : Axis) : Packet :=
  eleven (detTimes (Q i) (-(J i).1) (-(J i).2.1) (-(J i).2.2.1) (z₀ i j))

/-- Left wide packets with twice the P determinant minus the odd solution on even keys. -/
@[expose] def left (i : Index) (k : G) : Packet :=
  let x : Axis := k.val
  if k.val % 2 = 1 then a i x
  else twice (detTimes (P i) (I i).1 (I i).2.1 (I i).2.2.1 (T i x)) - a i x

/-- Right wide packets with a shifted sum corrected by the short vector on even keys. -/
@[expose] def right (i : Index) (k : G) : Packet := fun t =>
  let y : Axis := k.val
  if k.val % 2 = 1 then shortVector i y t
  else (∑ x ∈ (triad (Q i) ∪ M), shift (-(x*y)) (b i x) t) - shortVector i y t

/-- Four support and transform flatness tests at a wide position. -/
@[expose] def At (i : Index) (k : G) : Prop :=
  (First.flat (left i k) ↔ k ∉ A i) ∧
  (First.flat (right i k) ↔ k ∉ V i) ∧
  (First.flat (First.out (left i) k) ↔ k ∈ V i) ∧
  (First.flat (First.out (right i) k) ↔ k ∈ A i)

/-- Character evaluations of the left wide packets. -/
@[expose] def h (i : Index) (q : ℂ) := First.row q (left i)
/-- Character evaluations of the right wide packets. -/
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

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Wide
end
