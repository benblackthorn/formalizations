module

public import ConductorDescent.Census24.Convolution

/-!
# Reading the transform from the columns

The cyclic weight only depends on the time residue modulo r.
Each of the two transforms is therefore a sum of independent
column contributions.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical
open Packed renaming Bits → Frame

/-- Contribution of one column to one transform. -/
@[expose]
def place (r : ℕ) (neg : Bool) (j a : ℕ) : ℕ :=
  let g := fun d : ZMod 5 => Nat.mul (field a d.val) (factor r neg j d)
  Nat.add (g 0) (Nat.add (g 1) (Nat.add (g 2) (Nat.add (g 3) (g 4))))

variable {r : ℕ}

theorem sum_digits (f : ZMod 5 → ℕ) :
    ∑ d, f d = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  change (∑ d : Fin 5, (fun i : Fin 5 => f i) d) = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
  rfl

private theorem periodic {x y : ZMod 24} (hr : r ∣ 24)
    (h : (x.val : ZMod r) = y.val) (d : ZMod 5) (neg : Bool) :
    factor r neg x d = factor r neg y d := by
  have eq {u v : ZMod 24} (he : (u.val : ZMod r) = v.val) (a : ZMod 5) :
      atom r u.val a.val = atom r v.val a.val := by
    have ha := (Nat.ModEq.mul_left' 5 ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)).add_right
      (r*a.val)
    exact congrArg (256 ^ ·) ha
  cases neg
  · exact eq h d
  apply eq (a := -d)
  have hc : ZMod.castHom hr (ZMod r) x = ZMod.castHom hr (ZMod r) y := by
    simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using h
  simpa only [ZMod.castHom_apply, ZMod.cast_eq_val] using (show ZMod.castHom hr (ZMod r) (-x) =
      ZMod.castHom hr (ZMod r) (-y) by rw [map_neg, map_neg, hc])

theorem Reads.transform_eq {w : Word} {a : Frame} (ha : Reads r w a)
    (hw : Balanced w) (hr : r ∣ 24) (pos : 0 < r) (neg : Bool) :
    ∑ j ∈ range r, place r neg j (a j) = transform r neg w := by
  have h (j : ℕ) (hj : j < r) :
      place r neg j (a j) = ∑ x : ZMod 24,
        if x.val % r = j then factor r neg j (w x) else 0 := by
    rw [← sum_bin w r j (factor r neg j)]
    simp only [← ha.counts hw hj, sum_digits]
    rfl
  rw [sum_congr rfl (fun j hj => h j (mem_range.mp hj)), sum_comm, transform]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt _ pos))]
  apply periodic hr
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    rw [ZMod.val_natCast]
    exact ((Nat.mod_modEq _ 24).of_dvd hr).trans (Nat.mod_modEq x.val r))

end ConductorDescent.Census24
