module

public import Cyc22RadialBalance
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

open scoped BigOperators

/- Pick any original j ∈ B. The other ten equations are genuinely
   surjective on columns Aᶜ by the corresponding moved erasure. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Flux

open Cyc22.LengthInterface.Boundary renaming pad → extendByZero

private theorem extend_row (q : ℂ) (E C : Finset G) (v : ↥C → ℂ) (k : ↥E) :
    wave q (extendByZero C v) k.val = (subFourier q E C).mulVec v k := by
  let f := fun i => coeff q k.val i * extendByZero C v i
  change (∑ i : G, f i) = ∑ i : ↥C, coeff q k.val i.val * v i
  calc
    _ = ∑ i ∈ C, f i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ C) ?_
      intro i _ hi
      unfold f
      rw [extendByZero,dite_eq_right hi,mul_zero]
    _ = ∑ i : ↥C, f i.val :=
      Finset.sum_subtype C (p := fun i => i ∈ C) (fun _ => Iff.rfl) f
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      unfold f
      rw [extendByZero,dite_eq_left i.property]

theorem interpolate {q : ℂ} {C B : Finset G} (hq : IsPrimitiveRoot q 22)
    (live : Live q B C) {j : G} (hj : j ∈ B) (b : Vec) :
    ∃ y : Vec, On C y ∧ ∀ k ∈ B.erase j, wave q y k = b k := by
  have safe : Safe q B C := ((live_iff hq live.1 live.2.1).mp live).2.1
  let E := B.erase j
  let M := subFourier q E C
  have rk : M.rank = Fintype.card ↥E := by
    refine Nat.le_antisymm (Matrix.rank_le_card_height M) ?_
    rw [Fintype.card_coe,show E.card = 10 by
      unfold E
      rw [Finset.card_erase_of_mem hj,live.1]]
    exact safe j hj
  obtain ⟨v,hv⟩ := (Matrix.mulVec_surjective_iff_rank_eq_card.mpr rk)
    (fun k : ↥E => b k.val)
  refine ⟨extendByZero C v,?_,?_⟩
  · intro i hi
    rw [extendByZero,dite_eq_right hi]
  intro k hk
  exact (extend_row q E C v ⟨k,hk⟩).trans (congrFun hv ⟨k,hk⟩)

theorem wave_add (q : ℂ) (f g : Vec) (k : G) :
    wave q (fun i => f i + g i) k = wave q f k + wave q g k := by
  unfold wave
  simp only [mul_add,Finset.sum_add_distrib]

end Cyc22.LengthInterface.Boundary.Flux
end
