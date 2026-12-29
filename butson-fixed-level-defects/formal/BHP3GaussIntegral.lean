module

public import BHT4ResidueGraph
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Algebra.Ring.Prod

public section

/- One coefficient ring for the two characters. No denominator is put in
the integral lattice. The integer-word arithmetic is exactly Reads11. -/
namespace BHP3Rect.Integral
open BHP3CRT.Cubic

variable {K : Type*} [Field K]

private theorem read_zero (z : K) : Reads11 z 0 0 := by
  simpa only [Int.cast_zero] using Reads11.integer z 0

/-- Ring of paired evaluations at `z` and at the residue three modulo eleven. -/
def graph (z : K) (h : phi z = 0) : Subring (K × ZMod 11) where
  carrier := {p | Reads11 z p.1 p.2}
  zero_mem' := read_zero z
  one_mem' := by
    change Reads11 z 1 1
    simpa only [Int.cast_one] using Reads11.integer z 1
  add_mem' := by
    intro p q hp hq
    exact Reads11.add (show Reads11 z p.1 p.2 from hp) (show Reads11 z q.1 q.2 from hq)
  neg_mem' := by
    intro p hp
    change Reads11 z (-p.1) (-p.2)
    simpa only [zero_sub] using Reads11.sub (read_zero z) (show Reads11 z p.1 p.2 from hp)
  mul_mem' := by
    intro p q hp hq
    exact Reads11.mul h (show Reads11 z p.1 p.2 from hp) (show Reads11 z q.1 q.2 from hq)

variable {z : K}

/-- Projection to the original coefficient field. -/
def base (h : phi z = 0) : graph z h →+* K :=
  (RingHom.fst K (ZMod 11)).comp (graph z h).subtype

/-- Projection to the finite field of eleven elements. -/
def residue (h : phi z = 0) : graph z h →+* ZMod 11 :=
  (RingHom.snd K (ZMod 11)).comp (graph z h).subtype

/-- The fifth-root generator together with its residue three. -/
def generator (h : phi z = 0) : graph z h := ⟨(z,3),Reads11.generator z⟩

theorem base_gen (h : phi z = 0) : base h (generator h) = z := by rfl

theorem residue_gen (h : phi z = 0) : residue h (generator h) = 3 := by rfl

theorem faithful [CharZero K] (h : phi z = 0) (σ : K ≃+* K) (hz : σ z = z^2) :
    Function.Injective (base h) := by
  intro p q he
  apply Subtype.ext
  apply Prod.ext
  · exact he
  · have hp : Reads11 z p.val.1 p.val.2 := p.property
    have hq : Reads11 z q.val.1 q.val.2 := q.property
    change p.val.1 = q.val.1 at he
    rw [he] at hp
    exact Reads11.unique σ h hz hp hq

end BHP3Rect.Integral
