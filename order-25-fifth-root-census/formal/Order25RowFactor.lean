module

public import Order25RowSecant
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.ZMod

/-! Factor a permutation through its normalized direction and count the choices. -/

public section

namespace Order25.RowIncidence.Geometry
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

/-- A permutation fixing zero and one represents a direction modulo affine changes of values. -/
abbrev Line := {u : Equiv.Perm F // u 0 = 0 ∧ u 1 = 1}
/-- A nonzero slope and an arbitrary intercept for an affine permutation of the field. -/
abbrev Aff := {a : F // a ≠ 0} × F

/-- Subtract the value at zero and divide by the difference between the values at one and zero. -/
@[expose]
def normal (p : Equiv.Perm F) : Line :=
  ⟨ray (fun _ => p) 0,ray_zero _ _,ray_one _ _⟩

private theorem jump (p : Equiv.Perm F) : p 1 - p 0 ≠ 0 := by
  intro h
  exact one_ne_zero (p.injective (sub_eq_zero.mp h))

private theorem scale (p : Equiv.Perm F) (s : F) :
    p s - p 0 = (p 1 - p 0) * (normal p).val s :=
  dir_ray (fun _ => p) 0 s

theorem normal_line (l : Line) : normal l.val = l := by
  apply Subtype.ext
  apply Equiv.ext
  intro s
  have h := scale l.val s
  rw [l.property.1,l.property.2,sub_zero,sub_zero,one_mul] at h
  exact h.symm

/-- Postcompose a permutation with the affine map of prescribed slope and intercept. -/
@[expose]
def act (a : Aff) (p : Equiv.Perm F) : Equiv.Perm F where
  toFun s := a.1.val * p s + a.2
  invFun t := p.symm (a.1.val⁻¹ * (t - a.2))
  left_inv s := by
    change p.symm (a.1.val⁻¹ * (a.1.val * p s + a.2 - a.2)) = s
    rw [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ a.1.property,
      one_mul, Equiv.symm_apply_apply]
  right_inv t := by
    change a.1.val * p (p.symm (a.1.val⁻¹ * (t - a.2))) + a.2 = t
    rw [Equiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ a.1.property,
      one_mul, sub_add_cancel]

theorem act_free (p : Equiv.Perm F) {a b : Aff} (h : act a p = act b p) : a = b := by
  have read (x : F) : a.1.val * x + a.2 = b.1.val * x + b.2 := by
    have e := congrArg (fun u : Equiv.Perm F => u (p.symm x)) h
    change a.1.val * p (p.symm x) + a.2 = b.1.val * p (p.symm x) + b.2 at e
    rw [Equiv.apply_symm_apply] at e
    exact e
  have h₀ := read 0
  simp only [mul_zero,zero_add] at h₀
  have h₁ := read 1
  simp only [mul_one,h₀] at h₁
  exact Prod.ext (Subtype.ext (add_right_cancel h₁)) h₀

theorem normal_act (a : Aff) (p : Equiv.Perm F) : normal (act a p) = normal p := by
  apply Subtype.ext
  apply Equiv.ext
  intro s
  apply mul_left_cancel₀ (jump (act a p))
  rw [← scale]
  change a.1.val * p s + a.2 - (a.1.val * p 0 + a.2) =
    (a.1.val * p 1 + a.2 - (a.1.val * p 0 + a.2)) * (normal p).val s
  calc
    _ = a.1.val * (p s - p 0) := by ring
    _ = _ := by rw [scale p s]; ring

theorem line_iff (p q : Equiv.Perm F) :
    normal p = normal q ↔ ∃! a : Aff, act a q = p := by
  constructor
  · intro h
    let m := (p 1 - p 0) * (q 1 - q 0)⁻¹
    let a : Aff := (⟨m,mul_ne_zero (jump p) (inv_ne_zero (jump q))⟩,p 0 - m * q 0)
    have e : act a q = p := by
      apply Equiv.ext
      intro s
      change m * q s + (p 0 - m * q 0) = p s
      calc
        _ = p 0 + m * (q s - q 0) := by ring
        _ = p 0 + (p 1 - p 0) * (normal q).val s := by
          rw [scale q s]
          unfold m
          rw [mul_assoc (p 1 - p 0), ← mul_assoc (q 1 - q 0)⁻¹,
            inv_mul_cancel₀ (jump q), one_mul]
        _ = _ := by rw [← h, ← scale p s]; ring
    exact ⟨a,e,fun b hb => act_free q (hb.trans e.symm)⟩
  · rintro ⟨a,h,_⟩
    rw [← h, normal_act]

/-- Factor a permutation into its normalized direction and an affine change of values. -/
def factor : Equiv.Perm F ≃ Line × Aff where
  toFun p := (normal p,⟨p 1 - p 0,jump p⟩,p 0)
  invFun x := act x.2 x.1.val
  left_inv p := by
    apply Equiv.ext
    intro s
    change (p 1 - p 0) * (normal p).val s + p 0 = p s
    rw [← scale,sub_add_cancel]
  right_inv x := by
    apply Prod.ext
    · exact (normal_act x.2 x.1.val).trans (normal_line x.1)
    apply Prod.ext
    · apply Subtype.ext
      change x.2.1.val * x.1.val 1 + x.2.2 - (x.2.1.val * x.1.val 0 + x.2.2) =
        x.2.1.val
      rw [x.1.property.1,x.1.property.2]
      ring
    · change x.2.1.val * x.1.val 0 + x.2.2 = x.2.2
      rw [x.1.property.1, mul_zero,zero_add]

theorem sizes : Fintype.card (Equiv.Perm F) = 120 ∧
    Fintype.card Aff = 20 ∧ Fintype.card Line = 6 := by
  have hp : Fintype.card (Equiv.Perm F) = 120 := by
    rw [Fintype.card_perm, ZMod.card]; decide
  have ha : Fintype.card Aff = 20 := by
    rw [Fintype.card_prod, ZMod.card, show Fintype.card {a : F // a ≠ 0} = 4 by decide]
  have h := Fintype.card_congr factor
  rw [hp,Fintype.card_prod,ha] at h
  exact ⟨hp,ha,by omega⟩

end Order25.RowIncidence.Geometry
