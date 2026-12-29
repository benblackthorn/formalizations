module

public import Cyc22SquareKeelExtent
public import Cyc22Shared93Affine
import Mathlib.Data.Matrix.Mul

public section

namespace Cyc22.Shared93.Orbit

noncomputable section

variable {q : ℂ}

/-- Power of the chosen field element at a site index. -/
@[expose] def value (q : ℂ) (x : Site) : ℂ := q ^ x.val

/-- Root raised to the product of two lifted slopes. -/
@[expose] def twist (q : ℂ) (g h : Code) := value q (slope g * slope h)

open Cyc22.LengthInterface.Boundary.Gate.Root renaming periodic → mod_pow

private theorem add_val (hq : IsPrimitiveRoot q 22) (x y : Site) :
    value q (x+y) = value q x * value q y := by
  unfold value
  rw [ZMod.val_add, mod_pow hq, pow_add]

private theorem mul_val (hq : IsPrimitiveRoot q 22) (x y : Site) :
    value q (x*y) = value q x ^ y.val := by
  unfold value
  rw [ZMod.val_mul, mod_pow hq, pow_mul]

private theorem cancel (hq : IsPrimitiveRoot q 22) (x : Site) :
    value q (-x) * value q x = 1 := by
  rw [← add_val hq, neg_add_cancel]
  simp [value]

theorem twist_primitive (hq : IsPrimitiveRoot q 22) (g h : Code) :
    IsPrimitiveRoot (twist q g h) 22 := by
  obtain ⟨a, ha⟩ := slope_unit g
  obtain ⟨b, hb⟩ := slope_unit h
  have unit : (slope g * slope h) * (a*b) = 1 := by
    calc
      _ = (slope g*a) * (slope h*b) := by ring
      _ = _ := by rw [ha, hb, one_mul]
  have back : twist q g h ^ (a*b).val = q := by
    rw [twist, ← mul_val hq, unit]
    change q ^ 1 = q
    exact pow_one q
  constructor
  · unfold twist value
    rw [← pow_mul, Nat.mul_comm, pow_mul, hq.pow_eq_one, one_pow]
  · intro n hn
    apply hq.dvd_of_pow_eq_one
    calc
      q ^ n = (twist q g h ^ (a*b).val) ^ n := congrArg (fun z : ℂ => z^n) back.symm
      _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul, hn, one_pow]

theorem entry_lift (hq : IsPrimitiveRoot q 22) (b a : Bool) (g h : Code) (i j : Site) :
    entry q (lift b g i) (lift a h j) =
      value q (lift b g i * label a h.1) * entry (twist q g h) i j *
      value q (label b g.1 * (slope h * j)) := by
  have base (x y : Site) : entry q x y = value q (x*y) := by
    unfold Cyc22.LengthInterface.coeff value
    rw [ZMod.val_mul, mod_pow hq]
  have he : entry (twist q g h) i j = value q ((slope g * slope h * i) * j) := by
    calc
      _ = (twist q g h ^ i.val) ^ j.val := pow_mul _ _ _
      _ = _ := by symm; rw [mul_val hq, mul_val hq, twist]
  rw [he, base, ← add_val hq, ← add_val hq]
  congr 1
  unfold lift
  ring

/-- Bijection from the original shore to its affine image. -/
@[expose] def raised (b : Bool) (g : Code) (s : Shore) : ↥s ≃ ↥(act b g s) :=
  Equiv.ofBijective
    (fun i : ↥s => (⟨lift b g i.val, Finset.mem_image_of_mem _ i.property⟩ : ↥(act b g s)))
    (by
      constructor
      · intro i j he
        exact Subtype.ext (inject_lift b g (congrArg Subtype.val he))
      · rintro ⟨i, hi⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨⟨x, hx⟩, rfl⟩)

private theorem diagonal_bound {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A B : Matrix I J ℂ) (l : I → ℂ) (d : J → ℂ)
    (he : ∀ i j, A i j = l i * B i j * d j) : A.rank ≤ B.rank := by
  have hm : A = Matrix.diagonal l * B * Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, he]
  rw [hm]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_lift (hq : IsPrimitiveRoot q 22) (b a : Bool) (g h : Code) (s t : Shore) :
    (block q (act b g s) (act a h t)).rank = (block (twist q g h) s t).rank := by
  let er := (raised b g s).symm
  let ec := (raised a h t).symm
  let A := (block q (act b g s) (act a h t)).reindex er ec
  let B := block (twist q g h) s t
  let u (i : ↥s) := lift b g i.val * label a h.1
  let v (j : ↥t) := label b g.1 * (slope h * j.val)
  have he (i : ↥s) (j : ↥t) : A i j = value q (u i) * B i j * value q (v j) :=
    entry_lift hq b a g h i.val j.val
  have hr (i : ↥s) (j : ↥t) : B i j = value q (-u i) * A i j * value q (-v j) := by
    rw [he]
    calc
      _ = (value q (-u i) * value q (u i)) * B i j * (value q (-v j) * value q (v j)) := by
        rw [cancel hq, cancel hq, one_mul, mul_one]
      _ = _ := by ring
  rw [← Matrix.rank_reindex er ec (block q (act b g s) (act a h t))]
  exact le_antisymm
    (diagonal_bound A B (fun i => value q (u i)) (fun j => value q (v j)) he)
    (diagonal_bound B A (fun i => value q (-u i)) (fun j => value q (-v j)) hr)

end

end Cyc22.Shared93.Orbit

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport hiding Code

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Pair

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon

theorem bed_shift (b : Bool) (g : Code) (X Y : Finset Key) :
    act b g (bed false X Y) = bed b (travel g X) (travel g Y) := by
  unfold act bed Cyc22.Rect.Grading.Over.form travel
  have e : bitAt b false=b := by cases b <;> rfl
  have d : bitAt b true=(!b) := by cases b <;> rfl
  simp only [Finset.image_union, Finset.image_image, Function.comp_def,
    Bool.not_false, lift_label, e, d, moveKey]

theorem bed_rank {q : ℂ} (hq : IsPrimitiveRoot q 22)
    (b a : Bool) (g h : Code) (X Y M N : Finset Key) :
    (block q (bed b (travel g X) (travel g Y))
      (bed a (travel h M) (travel h N))).rank =
    (block (twist q g h) (bed false X Y) (bed false M N)).rank := by
  rw [←bed_shift,←bed_shift]
  exact rank_lift hq b a g h _ _

end Pair

end Keel

end Regular

end Grading

end Cyc22.Rect
