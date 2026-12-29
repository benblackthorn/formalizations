module

import RFT41C14SixSplitLift
public import RFT41C14BoundaryLayers
public import RFT21PrimeEliminate
public import Mathlib.Data.Fintype.EquivFin

public section

/- The prime-minor lemma is instantiated at W=−q on a genuinely
   selected subset of the labelled zeros. No rank table is assumed. -/
open RF.T41.Fourteen renaming seven_root → wave_primitive

noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Prime
  (square_zero)

theorem narrow (q : ℂ) (V : Layer) (x : Slice) (hit : ∀ j, j ∉ V → x j = 0)
    (i : K) : image q x i = ∑ j : ↥V, wave q i j.val * x j.val := by
  let a := fun t : K => wave q i t * x t
  have pick (t : K) : a t = ∑ j : ↥V, if t = j.val then a t else 0 := by
    by_cases ht : t ∈ V
    · rw [Finset.sum_eq_single_of_mem (f:=fun j : ↥V => if t = j.val then a t else 0)
        (⟨t,ht⟩ : ↥V) (Finset.mem_univ _) (fun j _ ne =>
          ite_eq_right (fun e => ne (Subtype.ext e.symm))),ite_eq_left rfl]
    · have zero : x t = 0 := hit t ht
      simp [a,zero]
  change (∑ t : K, a t) = _
  calc
    _ = ∑ t : K, ∑ j : ↥V, if t = j.val then a t else 0 :=
      Finset.sum_congr rfl (fun t _ => pick t)
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single_of_mem (f:=fun t : K => if t = j.val then a t else 0)
        j.val (Finset.mem_univ _) (fun _ _ h => ite_eq_right h),ite_eq_left rfl]

theorem value_inj {x y : K} (h : x.val = y.val) : x = y :=
  (ZMod.natCast_zmod_val x).symm.trans
    ((congrArg (fun t : ℕ => (t : K)) h).trans (ZMod.natCast_zmod_val y))

theorem thin (hq : IsPrimitiveRoot q 14) (I J : Layer) (x : Slice)
    (hit : ∀ i, i ∉ I → x i = 0) (van : ∀ j ∈ J, image q x j = 0)
    (size : I.card ≤ J.card) : x = 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨T,_,sub,num⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset J) (by simp) size
  let u : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let v : Fin I.card ≃ ↥T :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans num)).symm
  let a := fun j => (u j).val.val
  let b := fun j => (v j).val.val
  have inj : Function.Injective a := fun _ _ e => u.injective (Subtype.ext (value_inj e))
  have lt : ∀ j, a j < 7 := fun j => ZMod.val_lt (u j).val
  have root := wave_primitive hq
  have nodes : Function.Injective (fun j => (-q)^(b j)) := by
    intro i j e
    exact v.injective (Subtype.ext (value_inj (root.pow_inj
      (ZMod.val_lt (v i).val) (ZMod.val_lt (v j).val) e)))
  let z := fun j => x (u j).val
  have zero : z = 0 := by
    apply square_zero root a b inj lt nodes
    intro j
    rw [← van (v j).val (sub (v j).property),narrow q I x hit]
    apply Fintype.sum_equiv u
    intro i
    change (-q)^((u i).val.val*(v j).val.val) * x (u i).val =
      (-q)^((v j).val.val*(u i).val.val) * x (u i).val
    rw [Nat.mul_comm]
  funext i
  by_cases hi : i ∈ I
  · obtain ⟨j,e⟩ := u.surjective ⟨i,hi⟩
    have h : x (u j).val = 0 := congrFun zero j
    rw [e] at h
    exact h
  · exact hit i hi

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
