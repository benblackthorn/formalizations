module

public import BHP8CyclicCoordinate
public import BHP8ExternalFin
public import BHP8Track
public import BHP8WordHull

public section

open scoped Fin.NatCast

/- The singleton uses a genuine unit of level q and the positive first
   angle. Powers returning to tick zero suffice for every circle fibre. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Cyclic
open Butson.EightMoment.Rotation.Circles.Sync.External

/-- Generator coupling the distinguished circle point to one step in the cyclic group. -/
@[expose] def unit (q : ℕ) [NeZero q] : ↥({1} : Set (ZMod q)ˣ) → Track Circle q :=
  Function.const _ (point,Multiplicative.ofAdd 1)

theorem tick {q : ℕ} [NeZero q] (u : ↥({1} : Set (ZMod q)ˣ)) :
    ((unit q u).2.toAdd).val = (↑(u.val⁻¹) : ZMod q).val := by
  have a : u.val = 1 := u.property
  have b : asFin (1 : ZMod q) = 1 := by
    simpa only [Nat.cast_one] using (asFin_nat (q := q) 1)
  rw [a,inv_one]
  change (1 : Fin q).val = (1 : ZMod q).val
  rw [← b,asFin_val]

section
variable (q : ℕ) [NeZero q] [IsTopologicalGroup (Track Circle q)]

theorem repeat_letter (n : ℕ) :
    (point^n,Multiplicative.ofAdd (n : Fin q)) ∈ wordHull (unit q) := by
  induction n with
  | zero =>
    rw [pow_zero,Nat.cast_zero]
    exact (wordHull (unit q)).one_mem
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    exact (wordHull (unit q)).mul_mem ih (hull_letter (unit q) ⟨1,rfl⟩)

theorem at_period : (point^q,1) ∈ wordHull (unit q) := by
  have hz : (q : Fin q) = 0 := by
    rw [← asFin_nat,ZMod.natCast_self,asFin_zero]
  have m := repeat_letter q q
  rw [hz] at m
  exact m

end

theorem dense (q : ℕ) [NeZero q] [FirstCountableTopology (Track Circle q)]
    [IsTopologicalGroup (Track Circle q)] [CompactSpace (Track Circle q)] :
    DenseRange (denseWord (unit q)) := by
  let S := {z : Circle | (z,1) ∈ wordHull (unit q)}
  have cl : IsClosed S :=
    (hull_closed (unit q)).preimage
      (show Continuous (fun z : Circle => ((z,1) : Track Circle q)) from
        continuous_id.prodMk continuous_const)
  have a : (1 : Circle) ∈ S := (wordHull (unit q)).one_mem
  have m : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S := by
    intro x hx y hy
    have p : (x,1) ∈ wordHull (unit q) := hx
    have s : (y,1) ∈ wordHull (unit q) := hy
    have e := (wordHull (unit q)).mul_mem p s
    change (x*y,(1:Multiplicative (Fin q))*1) ∈ wordHull (unit q) at e
    rw [one_mul] at e
    exact e
  have v : ∀ x ∈ S, x⁻¹ ∈ S := by
    intro x hx
    have p : (x,1) ∈ wordHull (unit q) := hx
    have e := hull_inv (unit q) p
    change (x⁻¹,(1:Multiplicative (Fin q))⁻¹) ∈ wordHull (unit q) at e
    rw [inv_one] at e
    exact e
  have all := saturate_circle S cl a m v q (Nat.pos_of_ne_zero (NeZero.ne q)) (at_period q)
  refine dense_of_hull (unit q) ?_
  rintro ⟨x,y⟩
  obtain ⟨k,e⟩ := asFin.surjective y.toAdd
  have b : (k.val : Fin q) = y.toAdd := by
    rw [← asFin_nat,ZMod.natCast_zmod_val,e]
  have u : (point^k.val,y) ∈ wordHull (unit q) := by
    have w := repeat_letter q k.val
    rw [b] at w
    exact w
  have z : (x*(point^k.val)⁻¹,1) ∈ wordHull (unit q) := all _
  have f := (wordHull (unit q)).mul_mem z u
  change (x*(point^k.val)⁻¹*point^k.val,1*y) ∈ wordHull (unit q) at f
  rw [mul_assoc,inv_mul_cancel,mul_one,one_mul] at f
  exact f

end Butson.EightMoment.PeakBridge.Cyclic
