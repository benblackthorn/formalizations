module

public import BHPrintedPairStatements
public import BHFixedLevelStatements

public section

noncomputable section
namespace BHPrintedPair.Transfer

open Butson.FixedLevelStatement

private theorem push {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : X ≃ₗ[K] Y) (S : Set X) (T : Set Y)
    (h : ∀ x ∈ S, e x ∈ T) (x : X) (hx : x ∈ Submodule.span K S) :
    e x ∈ Submodule.span K T := by
  have le : Submodule.span K S ≤ (Submodule.span K T).comap e.toLinearMap := by
    apply Submodule.span_le.mpr
    intro u hu
    change e u ∈ Submodule.span K T
    exact Submodule.subset_span (h u hu)
  exact le hx

private theorem same_rank {K X Y : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (e : X ≃ₗ[K] Y) (S : Set X) (T : Set Y)
    (f : ∀ x ∈ S, e x ∈ T) (g : ∀ y ∈ T, e.symm y ∈ S) :
    Module.finrank K ↥(Submodule.span K S) = Module.finrank K ↥(Submodule.span K T) := by
  let w : ↥(Submodule.span K S) ≃ₗ[K] ↥(Submodule.span K T) := {
    toFun := fun x => ⟨e x.val, push e S T f _ x.property⟩
    invFun := fun y => ⟨e.symm y.val, push e.symm T S g _ y.property⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
    map_add' := fun x y => Subtype.ext (e.map_add x.val y.val)
    map_smul' := fun c x => Subtype.ext (e.map_smul c x.val)
  }
  exact w.finrank_eq

/-- Ordered sites (i,j) go to entry i j, never j i. -/
@[expose] def arrange (I K : Type) [Field K] : (I × I → K) ≃ₗ[K] Matrix I I K where
  toFun X := Matrix.of fun i j => X (i,j)
  invFun Y := fun p => Y p.1 p.2
  left_inv X := by funext p; cases p; rfl
  right_inv Y := by apply Matrix.ext; intro i j; rfl
  map_add' X Y := by apply Matrix.ext; intro i j; rfl
  map_smul' c X := by apply Matrix.ext; intro i j; rfl

variable {I K : Type} [Fintype I] [Field K]

theorem full (f : K →+* ℂ) (H : Matrix I I ℂ) :
    defect f H = (P8.fullRank f H : ℝ) := by
  exact congrArg (fun n : ℕ => (n : ℝ))
    (same_rank (arrange I K) (tangent f H) (P8.rows f H)
      (fun _ h => h) (fun _ h => h))

theorem marked (f : K →+* ℂ) (H : Matrix I I ℂ) (o : I) :
    primed f H o = (P8.firstRank f H o : ℝ) := by
  exact congrArg (fun n : ℕ => (n : ℝ))
    (same_rank (arrange I K) (pinned f H o) (P8.atFirst f H o)
      (fun _ h => h) (fun _ h => h))

end BHPrintedPair.Transfer
