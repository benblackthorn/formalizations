module

public import Order25LinesStatement
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-! Construct the secondary coordinates that realize an ordinary equivalence. -/

public section

namespace LegendrePairs.Order25.Lines

attribute [local instance] primeFiveFact

variable {B C : Chart}

/-- The permutation t ↦ qt + e of the field for a nonzero scale q. -/
@[expose]
def aff (q e : F) (hq : q ≠ 0) : Equiv.Perm F where
  toFun t := q*t+e
  invFun t := q⁻¹*(t-e)
  left_inv t := by
    change q⁻¹ * (q * t + e - e) = t
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ hq, one_mul]
  right_inv t := by
    change q * (q⁻¹ * (t - e)) + e = t
    rw [← mul_assoc, mul_inv_cancel₀ hq, one_mul, sub_add_cancel]

/-- Permute the fibres and apply a separate inner permutation in each original fibre. -/
@[expose]
def liftPerm (r : Equiv.Perm F) (u : F → Equiv.Perm F) : Equiv.Perm Axis where
  toFun i := (r i.1, u i.1 i.2)
  invFun j := (r.symm j.1, (u (r.symm j.1)).symm j.2)
  left_inv i := by simp
  right_inv j := by simp

theorem standard (B : Chart) (c : F) : Shift B (fun j => c*j.1) := by
  refine ⟨by simp, liftPerm (Equiv.refl _) (fun _ => aff 1 c one_ne_zero),
    (fun _ => 0), ?_⟩
  intro i j
  change A B (i.1,1*i.2+c) j = A B i j + c*j.1 + 0
  simp only [A]
  ring

/-- A normalized shift is read at the original column (1,0). -/
def shiftIndex (h : Five B) : {v // Shift B v} ≃ F where
  toFun v := v.val (1,0)
  invFun c := ⟨fun j => c*j.1, standard B c⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    obtain ⟨c,hc⟩ := h v.val v.property
    change v.val (1,0)*j.1 = v.val j
    rw [hc (1,0), hc j]; simp
  right_inv c := by simp

theorem Ordinary.back (h : Ordinary B C) : Ordinary C B := by
  obtain ⟨R,S,α,β,h⟩ := h
  refine ⟨R.symm,S.symm,(fun i => -α (R.symm i)),(fun j => -β (S.symm j)),?_⟩
  intro i j
  rw [h (R.symm i) (S.symm j), R.apply_symm_apply, S.apply_symm_apply]
  ring

/-- The explicit secondary coordinates and both actual gauge terms.
    No assumption on either translation count is needed. -/
theorem realize (h : Reach B C) : Ordinary B C := by
  obtain ⟨r,q,e,f,g,a,b,c,d,hq,ha,hπ,hD⟩ := h
  let R := liftPerm r (fun s => aff q⁻¹ (q⁻¹*g s) (inv_ne_zero hq))
  let S := liftPerm (aff q e hq) (fun k => aff (a k) (b k) (ha k))
  let α := fun i : Axis => f i.1 - e*(q⁻¹*i.2+q⁻¹*g i.1)
  let β := fun j : Axis => d j.1 + j.2*c j.1
  refine ⟨R,S,α,β,?_⟩
  rintro ⟨s,z⟩ ⟨k,y⟩
  change A C (s,z) (k,y) =
    A B (r s,q⁻¹*z+q⁻¹*g s) (q*k+e,a k*y+b k) +
      (f s - e*(q⁻¹*z+q⁻¹*g s)) + (d k + y*c k)
  have first : (q⁻¹*z+q⁻¹*g s)*(q*k+e) =
      z*k + k*g s + e*(q⁻¹*z+q⁻¹*g s) := by
    calc
      _ = (q⁻¹*q)*(z*k+k*g s) + e*(q⁻¹*z+q⁻¹*g s) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hq, one_mul]
  simp only [A,hD,hπ,first]
  ring

end LegendrePairs.Order25.Lines
