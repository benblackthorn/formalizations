module

public import BHFifthSharpStatement

import BHFifthTrace
import BHFifthChange
import BHFifthDecoded
import BHPrintedPairProfiles
import BHP12TransposeRows
import BHP12OrdinarySizes
import BHP12DecoderNormalize
import BHP12ModelOptimizer

/-! To recover the printed row convention we exchange the two coordinates
on both axes and transpose. This preserves ordinary monomial equivalence
in both directions, including arbitrary phases on both axes. -/

public section

namespace Butson.Fifth

open Quintic DirectionLaw DirectionLaw.Optimizer DirectionLaw.Optimizer.Monomial

private theorem exchange {A B : Board} (e : Equiv.Perm Index) (h : Ordinary A B) :
    Ordinary (BHP12Block.turn e e A) (BHP12Block.turn e e B) := by
  obtain ⟨r,c,a,b,ha,hb,k⟩ := h
  refine ⟨(e.trans c).trans e.symm, (e.trans r).trans e.symm, b ∘ e, a ∘ e,
    fun i => hb _, fun j => ha _, ?_⟩
  intro i j
  simp only [BHP12Block.turn, Matrix.of_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    Function.comp_apply, k, mul_comm (b _)]

private theorem chart (π : Profile) :
    matrix π = BHP12Block.turn (Equiv.prodComm F F) (Equiv.prodComm F F) (board π) := by
  rw [BHPrintedPair.Transfer.Quintic.every_profile]
  apply Matrix.ext
  rintro ⟨s,a⟩ ⟨t,y⟩
  change positive 5 ^ (s*t + a*π s y).val = positive 5 ^ (t*s + a*π s y).val
  rw [mul_comm s t]

private theorem ordinary_iff (π τ : Profile) :
    Ordinary (matrix π) (matrix τ) ↔ Ordinary (board π) (board τ) := by
  rw [chart, chart]
  constructor
  · intro h
    have k := exchange (Equiv.prodComm F F).symm h
    rw [BHP12Block.turn_twice, BHP12Block.turn_twice] at k
    exact k
  · exact exchange _

/-- Explicit affine changes of the inner output and the one common change of input. -/
theorem normalization : Normalization := by
  intro π
  let f (i : F) := (π 0).symm.trans (π i)
  let u (i : F) := Decoder.unitAt (f i 1 - f i 0)
    (sub_ne_zero.mpr ((f i).injective.ne (by decide)))
  let a (i : F) := (u i)⁻¹
  let b (i : F) := -((u i).inv * f i 0)
  let ν : Profile := fun i => (f i).trans (fibre (a i) (b i))
  have e (i x : F) : ν i x = (a i).val * f i x + b i := rfl
  have g (x : F) : f 0 x = x := (π 0).apply_symm_apply x
  have u0 : u 0 = 1 := by
    apply Units.ext
    change f 0 1 - f 0 0 = (1 : F)
    rw [g,g,sub_zero]
  have a0 : a 0 = 1 := by simp only [a,u0,inv_one]
  have b0 : b 0 = 0 := by simp only [b,g,mul_zero,neg_zero]
  have atZero : ν 0 = Equiv.refl F := by
    exact Equiv.ext fun x => by simp only [e, g, a0, b0, Units.val_one, one_mul, add_zero,
      Equiv.refl_apply]
  have fixed (i : F) : ν i 0 = 0 ∧ ν i 1 = 1 := by
    change (u i).inv * f i 0 + -((u i).inv * f i 0) = 0 ∧
      (u i).inv * f i 1 + -((u i).inv * f i 0) = 1
    rw [add_neg_cancel, ← sub_eq_add_neg, ← mul_sub]
    exact ⟨rfl, (u i).inv_val⟩
  have eq : Related π ν := by
    refine ⟨(π 0).symm,1,0,a,b,fun i x => ?_⟩
    rw [Units.val_one,one_mul,add_zero]
    exact e i x
  exact ⟨⟨ν,atZero,fixed⟩,a,b,a0,b0,e,(ordinary_iff π ν).mpr (ordinary_of_related eq),
    (same_sizes eq).1, Orbit.preserved eq⟩

/-- Cyclic order detects the two special equivalence classes in the original coordinates. -/
theorem physical_classes : PhysicalClasses := by
  intro π
  have five := Orbit.fourier.1
  have ten : cyclic J = 10 := by rw [literal,exceptional_orders.1]
  rw [ordinary_iff, ordinary_iff]
  constructor
  · constructor
    · intro h
      rcases Arrangement.profiles π with ⟨_,_,_,k⟩ | ⟨_,_,k,_⟩ | ⟨_,_,_,k⟩
      · exact ordinary_of_related k
      · omega
      · omega
    · exact fun h => (ordinary_sizes h).1.symm.trans five
  · constructor
    · intro h
      rcases Arrangement.profiles π with ⟨_,_,k,_⟩ | ⟨_,_,_,k⟩ | ⟨_,_,_,k⟩
      · omega
      · exact ordinary_of_related k
      · omega
    · exact fun h => (ordinary_sizes h).1.symm.trans ten

end Butson.Fifth
