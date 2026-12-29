module

public import Cyc22EraseSplitFifthMask

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- Fifth powers classify the complex five-slot sums only after
   the four lower moments vanish. No signal entry is reduced. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
open scoped BigOperators Classical
open Dyad
open Trace
open Quartic

variable {P N : Finset F} {q : ℂ}

/-- Character sum over the chosen half at frequency a. -/
@[expose] def tones (q : ℂ) (P : Finset F) (a : F) := ∑ j ∈ P, chi q (a*j)

theorem lift_tones (q : ℂ) (P : Finset F) (a : F) (k : ℕ) :
    Code q k (tones q P a) (a^k * mass P k) := by
  simpa only [Trace.B,side,id_eq,sub_zero,zero_mul,neg_zero,add_zero,mul_pow,
    ← Finset.mul_sum,tones,mass] using (code_side q k P id 0 a 0)

theorem tones_read (hq : IsPrimitiveRoot q 22) (pair : Halves P N) (x y : F)
    (eqn : tones q P x = tones q P y) : x^5 = y^5 :=
  mul_right_cancel₀ (fifth_ne pair.pos pair.left)
    (code_nine (lift_tones q P x 5) (lift_tones q P y 5)
      hq (by decide) (by decide) eqn)

theorem tones_move (q : ℂ) (pair : Halves P N)
    (h1 : mass P 1=0) (h2 : mass P 2=0) (h3 : mass P 3=0) (h4 : mass P 4=0)
    (x y : F) (nx : x ≠ 0) (ny : y ≠ 0) (eqn : x^5 = y^5) :
    tones q P x = tones q P y := by
  let c := x / y
  have nc : c ≠ 0 := div_ne_zero nx ny
  have ratio : c*y = x := div_mul_cancel₀ x ny
  have pow : c^5 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 5 ny)
    rw [← mul_pow,ratio,eqn,one_mul]
  have keep (j : F) : (c*j ∈ P) ↔ j ∈ P := by
    by_cases z : j=0
    · simp [z]
    have e := mask pair.pos pair.left h1 h2 h3 h4 (c*j) (mul_ne_zero nc z)
    rw [mul_pow,pow,one_mul,mask pair.pos pair.left h1 h2 h3 h4 j z] at e
    have ne : (-1:F) ≠ 1 := by decide
    by_cases hj : j ∈ P <;> by_cases cj : c*j ∈ P <;>
      simp [hj,cj,ne,Ne.symm ne] at e ⊢
  let perm : F ≃ F := {
    toFun := fun j => c*j
    invFun := fun j => j/c
    left_inv := by
      intro j
      apply mul_right_cancel₀ nc
      rw [div_mul_cancel₀ _ nc,mul_comm]
    right_inv := by
      intro j
      change c * (j / c) = j
      rw [mul_comm,div_mul_cancel₀ _ nc] }
  have read (z : F) :
      tones q P z = ∑ j : F, if j ∈ P then chi q (z*j) else 0 := by
    have f : Finset.univ.filter (fun j : F => j ∈ P) = P := by ext; simp
    rw [← Finset.sum_filter,f]; rfl
  rw [read,read]
  refine Fintype.sum_equiv perm _ _ ?_
  intro j
  change (if j ∈ P then chi q (x*j) else 0) =
    if c*j ∈ P then chi q (y*(c*j)) else 0
  rw [show y*(c*j) = x*j by rw [← ratio]; ring]
  by_cases h : j ∈ P
  · rw [ite_eq_left h,ite_eq_left ((keep j).mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun e => h ((keep j).mp e))]

theorem three_equal (hq : IsPrimitiveRoot q 22) (pair : Halves P N)
    (h1 : mass P 1=0) (h2 : mass P 2=0) (h3 : mass P 3=0) (h4 : mass P 4=0)
    (a b c : F) (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0)
    (X Y Z : ℂ) (nx : X ≠ 0) (ny : Y ≠ 0) (nz : Z ≠ 0)
    (sum : X + Y + Z = 0)
    (row : X * tones q P a + Y * tones q P b + Z * tones q P c = 0) :
    a^5 = c^5 ∧ b^5 = c^5 := by
  have repeat5 : a^5=b^5 ∨ a^5=c^5 ∨ b^5=c^5 := by
    rcases fifth_sign a na with ha|ha <;> rcases fifth_sign b nb with hb|hb <;>
      rcases fifth_sign c nc with hc|hc <;> simp [ha,hb,hc]
  have move := tones_move q pair h1 h2 h3 h4
  rcases repeat5 with ab|ac|bc
  · have same := move a b na nb ab
    rw [same] at row
    have eqn : tones q P b = tones q P c := by
      apply mul_left_cancel₀ nz
      calc
        _ = (X+Y+Z)*tones q P b - (X*tones q P b+Y*tones q P b) := by ring
        _ = (X*tones q P b+Y*tones q P b+Z*tones q P c) -
            (X*tones q P b+Y*tones q P b) := by rw [sum,zero_mul,row]
        _ = _ := by ring
    have e := tones_read hq pair _ _ eqn
    exact ⟨ab.trans e,e⟩
  · have same := move a c na nc ac
    rw [same] at row
    have eqn : tones q P b = tones q P c := by
      apply mul_left_cancel₀ ny
      calc
        _ = (X*tones q P c+Y*tones q P b+Z*tones q P c) -
            (X*tones q P c+Z*tones q P c) := by ring
        _ = (X+Y+Z)*tones q P c - (X*tones q P c+Z*tones q P c) :=
          by rw [sum,zero_mul,row]
        _ = _ := by ring
    exact ⟨ac,tones_read hq pair _ _ eqn⟩
  · have same := move b c nb nc bc
    rw [same] at row
    have eqn : tones q P a = tones q P c := by
      apply mul_left_cancel₀ nx
      calc
        _ = (X*tones q P a+Y*tones q P c+Z*tones q P c) -
            (Y*tones q P c+Z*tones q P c) := by ring
        _ = (X+Y+Z)*tones q P c - (Y*tones q P c+Z*tones q P c) :=
          by rw [sum,zero_mul,row]
        _ = _ := by ring
    exact ⟨tones_read hq pair _ _ eqn,bc⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quintic
end
