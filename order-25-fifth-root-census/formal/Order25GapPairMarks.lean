module

public import Order25GapPairTangent
public import Order25LinesPhysical
import Order25GapPairPhysical
import Order25LinesEntries
import Mathlib.LinearAlgebra.Dimension.Constructions

public section

/- Independent physical row mark a and column mark d. The auxiliary
   scalar remembers the difference of the two border readings; it
   prevents counting the corner twice. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair

open scoped ComplexConjugate
open LegendrePairs.Order25.Lines (Gram axis_card)
open Sampling

variable {K : Type} [Field K]

/-- The tangent subspace with velocities zero on row a and column d. -/
@[expose]
def marked (σ : K →+* ℂ) (H : Square) (a d : Axis) : Submodule K (Mat K) where
  carrier := cut σ H a d
  zero_mem' := ⟨(tangent σ H).zero_mem,fun _ => rfl,fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨hx,hxd,hxa⟩ ⟨hy,hyd,hya⟩
    refine ⟨(tangent σ H).add_mem hx hy,?_,?_⟩
    · intro i
      change X i d + Y i d = 0
      rw [hxd,hyd,zero_add]
    · intro j
      change X a j + Y a j = 0
      rw [hxa,hya,zero_add]
  smul_mem' := by
    rintro c X ⟨hx,hxd,hxa⟩
    refine ⟨(tangent σ H).smul_mem c hx,?_,?_⟩
    · intro i
      change c * X i d = 0
      rw [hxd,mul_zero]
    · intro j
      change c * X a j = 0
      rw [hxa,mul_zero]

theorem mark_read (σ : K →+* ℂ) (H : Square) (a d : Axis) :
    markDim σ H a d = Module.finrank K ↥(marked σ H a d) := by
  have e : Submodule.span K (cut σ H a d) = marked σ H a d := by
    change Submodule.span K (marked σ H a d : Set (Mat K)) = marked σ H a d
    rw [Submodule.span_eq]
  exact congrArg (fun P : Submodule K (Mat K) => Module.finrank K ↥P) e

/-- The rephasing u(i) + v(j) − v(d) has the prescribed column u at d. -/
def stripe (d : Axis) (u v : Axis → K) : Mat K :=
  Matrix.of fun i j => u i + v j - v d

theorem stripe_mem (σ : K →+* ℂ) {H : Square} (gram : Gram H)
    (d : Axis) (u v : Axis → K) : stripe d u v ∈ tangent σ H := by
  intro i l ne
  have diff (j : Axis) :
      σ (stripe d u v i j) - σ (stripe d u v l j) = σ (u i - u l) := by
    rw [← map_sub]
    apply congrArg σ
    change u i + v j - v d - (u l + v j - v d) = _
    ring
  simp only [diff,← Finset.sum_mul]
  rw [gram i l,ite_eq_right ne,zero_mul]

/-- Subtract row a and column d of the velocity matrix and add back their common entry. -/
def center (a d : Axis) (X : Mat K) : Mat K :=
  Matrix.of fun i j => X i j - X i d - X a j + X a d

theorem center_mem (σ : K →+* ℂ) {H : Square} (gram : Gram H)
    (a d : Axis) (X : Mat K) (hx : X ∈ tangent σ H) :
    center a d X ∈ marked σ H a d := by
  refine ⟨?_,?_,?_⟩
  · have e : center a d X = X - stripe d (fun i => X i d) (fun j => X a j) := by
      apply Matrix.ext
      intro i j
      change X i j - X i d - X a j + X a d = X i j - (X i d + X a j - X a d)
      ring
    rw [e]
    exact (tangent σ H).sub_mem hx (stripe_mem σ gram d _ _)
  · intro i
    change X i d - X i d - X a d + X a d = 0
    ring
  · intro j
    change X a j - X a d - X a j + X a d = 0
    ring

/-- Split off both boundary vectors by adjoining one scalar for the common corner. -/
def splitBorders (σ : K →+* ℂ) {H : Square} (gram : Gram H) (a d : Axis) :
    (↥(tangent σ H) × K) ≃ₗ[K] (↥(marked σ H a d) × ((Axis → K) × (Axis → K))) where
  toFun X :=
    (⟨center a d X.1.val,center_mem σ gram a d X.1.val X.1.property⟩,
      fun i => X.1.val i d,fun j => X.1.val a j + X.2)
  invFun Y :=
    (⟨Y.1.val + stripe d Y.2.1 Y.2.2,
      (tangent σ H).add_mem Y.1.property.1 (stripe_mem σ gram d _ _)⟩,
      Y.2.2 d - Y.2.1 a)
  left_inv X := by
    apply Prod.ext
    · apply Subtype.ext
      apply Matrix.ext
      intro i j
      let Y := X.1.val
      change Y i j - Y i d - Y a j + Y a d +
        (Y i d + (Y a j + X.2) - (Y a d + X.2)) = Y i j
      ring
    · change X.1.val a d + X.2 - X.1.val a d = X.2
      ring
  right_inv Y := by
    let Z := Y.1.val
    let u := Y.2.1
    let v := Y.2.2
    have col : ∀ i, Z i d = 0 := Y.1.property.2.1
    have row : ∀ j, Z a j = 0 := Y.1.property.2.2
    apply Prod.ext
    · apply Subtype.ext
      apply Matrix.ext
      intro i j
      change Z i j + (u i + v j - v d) - (Z i d + (u i + v d - v d)) -
        (Z a j + (u a + v j - v d)) + (Z a d + (u a + v d - v d)) = Z i j
      rw [col i,row j,col a]
      ring
    · apply Prod.ext
      · funext i
        change Z i d + (u i + v d - v d) = u i
        rw [col i]
        ring
      · funext j
        change Z a j + (u a + v j - v d) + (v d - u a) = v j
        rw [row j]
        ring
  map_add' X Y := by
    let U := X.1.val
    let V := Y.1.val
    apply Prod.ext
    · apply Subtype.ext
      apply Matrix.ext
      intro i j
      change U i j + V i j - (U i d + V i d) - (U a j + V a j) + (U a d + V a d) =
        (U i j - U i d - U a j + U a d) + (V i j - V i d - V a j + V a d)
      ring
    · apply Prod.ext
      · rfl
      · funext j
        change U a j + V a j + (X.2 + Y.2) = (U a j + X.2) + (V a j + Y.2)
        ring
  map_smul' c X := by
    let U := X.1.val
    apply Prod.ext
    · apply Subtype.ext
      apply Matrix.ext
      intro i j
      change c * U i j - c * U i d - c * U a j + c * U a d =
        c * (U i j - U i d - U a j + U a d)
      ring
    · apply Prod.ext
      · rfl
      · funext j
        change c * U a j + c * X.2 = c * (U a j + X.2)
        exact (mul_add _ _ _).symm

theorem restore_marks (σ : K →+* ℂ) (b : Bool) (a d : Axis) :
    fullDim σ (board b 1) = markDim σ (board b 1) a d + 49 := by
  have e := (splitBorders σ (both_grams b 1 (by decide)).1 a d).finrank_eq
  rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_prod,
    CommSemiring.finrank_self,Module.finrank_pi,axis_card] at e
  rw [full_read,mark_read]
  have trim (s t : ℕ) (h : s + 1 = t + (25 + 25)) : s = t + 49 :=
    Nat.add_right_cancel (show s + 1 = t + 49 + 1 from h)
  exact trim _ _ e

end LegendrePairs.Order25.FifthCensus.GapPair
end
