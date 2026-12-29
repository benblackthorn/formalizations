module

public import Order25GapPairRoll
import Order25GapPairReturn
import Order25GapPairEqual
import Order25GapPairMarks
import Order25GapPairMate
import Order25GapPairWitness
import Order25GapPairPhysical
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Compute the two defects for both matrices with independent row and column marks, which may
coincide. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

namespace Reset

/-- Primary solutions at zero phase have independent samples on all unmixed and mixed cycles. -/
def oneSamples : ↥(oneClock false) ≃ₗ[ℂ] ((Pure → ℂ) × (Extra → ℂ)) where
  toFun x := (pureRead x.val,extraRead x.val)
  invFun fv := ⟨assemble fv.1 (spread fv.2),insert_single fv.1 fv.2⟩
  left_inv x := by
    apply Subtype.ext
    have h := (one_edges false x.val).mp x.property
    change assemble (pureRead x.val) (spread (extraRead x.val)) = x.val
    rw [← recover h]
    exact assemble_read h
  right_inv fv := Prod.ext (read_pure fv.1 (spread fv.2)) (read_extra fv.1 fv.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem oneSamples_apply (x : ↥(oneClock false)) :
    oneSamples x = (pureRead x.val,extraRead x.val) := by rfl

theorem size : Fintype.card Extra = 48 := by
  have away : Fintype.card Away = 4 := by decide
  have bits : Fintype.card Bool = 2 := by decide
  simp only [Extra,Lane,Fintype.card_prod,Fintype.card_sum,nz_size,away,bits]

theorem single_size : Module.finrank ℂ ↥(oneClock false) = 113 := by
  rw [oneSamples.finrank_eq,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    pure_size,size]

end Reset

theorem full_real (b : Bool) : fullDim Complex.ofRealHom (board b 1) = 113 := by
  have e := (scalar_descent false).1.trans Reset.single_size
  cases b with
  | false => exact e
  | true => exact Gauge.same_real.trans e

theorem mark_real (b : Bool) (a d : Axis) :
    markDim Complex.ofRealHom (board b 1) a d = 64 := by
  have e : markDim Complex.ofRealHom (board b 1) a d + 49 = 64 + 49 :=
    (restore_marks Complex.ofRealHom b a d).symm.trans (full_real b)
  exact Nat.add_right_cancel e

theorem exact_ranks (b : Bool) (a d : Axis) : ranks b a d := by
  cases b with
  | false => exact ⟨full_real false,Flat.flat_full,mark_real false a d,Flat.flat_mark a d⟩
  | true => exact ⟨full_real true,tilted_full,mark_real true a d,tilted_mark a d⟩

theorem physical_ranks :
    IsPrimitiveRoot root 5 ∧ (∀ b : Bool, physical b) ∧
      ∀ (b : Bool) (a d : Axis), ranks b a d :=
  ⟨primitive,input,exact_ranks⟩

end LegendrePairs.Order25.FifthCensus.GapPair
end
