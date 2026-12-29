module

import RFT41C14SixSplitLift
public import RFT41C14BoundaryInv
public import RFT21PrimeSpecialize

public section

/- A mixed sign row cannot be missing any wave coefficient.
   This includes the frequency zero, even if the singleton key
   coincides with the missing long key. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

open Polynomial
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
  (reduce_at_one)

theorem stripe_nz (hq : IsPrimitiveRoot q 14) (Z : Layer)
    (lo : 0 < Z.card) (hi : Z.card < 7) (u : K) :
    (∑ t : K, (stripe Z t:ℂ) * ψ q (u*t)) ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h
  let P : ℤ[X] := ∑ t : K, C (stripe Z t) * X^(u*t).val
  have eq : aeval (-q) P = 0 := by
    simpa [P,ψ,map_sum] using h
  have v : (∑ t : K, (stripe Z t:K) * (1:K)) = 0 := by
    simpa [P,map_sum] using reduce_at_one (wave_primitive hq) P eq
  rw [stripe_sum] at v
  have z : (7 : K) = 0 := by decide
  have two : (2:K) ≠ 0 := by decide
  have m : (Z.card:K) ≠ 0 := by
    intro n
    have t := congrArg ZMod.val n
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt hi,show (0:K).val = 0 by rfl] at t
    omega
  have e : (7:K) - 2*(Z.card:K) = 0 := by simpa [ZMod.card] using v
  rw [z,zero_sub,neg_eq_zero] at e
  exact mul_ne_zero two m e

theorem singleton_key (N : Layer) (h : N.card = 1) :
    ∃ n, ∀ i : K, i ∈ N ↔ i = n := by
  let e : ↥N ≃ Fin 1 := Fintype.equivFinOfCardEq ((Fintype.card_coe N).trans h)
  let n := e.symm 0
  refine ⟨n.val,fun i => ⟨fun m => ?_,fun z => z.symm ▸ n.property⟩⟩
  have s : e ⟨i,m⟩ = e n := Fin.ext (by omega)
  exact congrArg Subtype.val (e.injective s)

theorem one_image (hq : IsPrimitiveRoot q 14) (x : Slice) (n : K)
    (hx : ∀ i, i ≠ n → x i = 0) (t : K) :
    image q x t = ψ q (n*t) * x n := by
  rw [image_eq hq,Finset.sum_eq_single_of_mem n (Finset.mem_univ _)
    (fun i _ ne => by rw [hx i ne,mul_zero])]

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
