module

public import Cyc22FixtureMomentRead
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank

public section

/- Bilinear transpose at the original positive root. No Galois
or rank ticket is used to manufacture the left relation. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
open scoped Matrix

variable {K : Type} [Field K] [CharZero K] {q : K} {w : Mask}

omit [CharZero K] in
theorem full_of_left
    (h : ∀ v : G → K, Left22 q w v → ∀ i, v i=0) :
    physical q w = w.1.card := by
  let M := (table q (key w.1) (key w.2))ᵀ
  have ker : LinearMap.ker M.mulVecLin = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hu
    let v : G → K := fun i => if hi : i ∈ w.1 then u ⟨i,hi⟩ else 0
    have off (i : G) (hi : i ∉ w.1) : v i=0 := dite_eq_right hi
    have hv : Left22 q w v := by
      refine ⟨off,?_⟩
      intro k hk
      let f := fun i : G => v i*q^(i.val*k.val)
      have extend : (∑ i ∈ w.1, f i) = ∑ i : G, f i :=
        Finset.sum_subset (Finset.subset_univ w.1) (by
          intro i _ hi
          dsimp only [f]
          rw [off i hi,zero_mul])
      calc
        _ = ∑ i ∈ w.1, f i := extend.symm
        _ = ∑ i : ↥w.1, f i.val :=
          Finset.sum_subtype w.1 (p := fun i => i ∈ w.1) (fun _ => Iff.rfl) f
        _ = ∑ i : ↥w.1, M ⟨k,hk⟩ i * u i := by
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [f,v]
          rw [dite_eq_left i.property,mul_comm]
          rfl
        _ = 0 := congrFun hu ⟨k,hk⟩
    change u=0
    funext i
    have hv0 := h v hv i.val
    simpa only [v,dite_eq_left i.property,Pi.zero_apply] using hv0
  have hr : M.rank = Module.finrank K (LinearMap.range M.mulVecLin) :=
    (Matrix.finrank_range_mulVecLin M).symm
  have dim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [← hr,ker,Module.finrank_pi,Fintype.card_coe] at dim
  simpa [physical,M,Matrix.rank_transpose] using dim

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
