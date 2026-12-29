module

public import BHT11DirectCharacters
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectGround
import BHT11DirectPhysicalRank
import BHT11DirectReal
import BHT11DirectRational
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open Module
open BHT11Direct.Sectors
open BHT11Levels (Axis)
open BHT11Amplify (gap rational full)

/-- Read a real matrix in the subspace as a vector indexed by ordered pairs. -/
private def flatten {I : Type} (V : Submodule ℝ (Matrix I I ℝ)) :
    ↥V →ₗ[ℝ] (I × I → ℝ) where
  toFun X e := X.val e.1 e.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ceiling {I : Type} [Fintype I] (A : Matrix I I ℂ) :
    gap A ≤ (Fintype.card I)^2 := by
  let V := kernel Complex.ofRealHom A
  have inj : Function.Injective (flatten V) := by
    intro X Y h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    exact congrFun h (i,j)
  let b := finBasis ℝ ↥V
  have hi : LinearIndependent ℝ (fun j => flatten V (b j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h
    apply Fintype.linearIndependent_iff.mp b.linearIndependent c
    apply inj
    rw [map_sum,map_zero]
    simpa only [map_smul] using h
  have e := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,finrank_pi,Fintype.card_prod] at e
  unfold gap
  rw [literal,pow_two]
  change finrank ℝ ↥V - rational A ≤ Fintype.card I * Fintype.card I
  exact (Nat.sub_le _ _).trans e

theorem axis_size (q p r : ℕ) [NeZero q] [NeZero p] :
    Fintype.card (Axis q p r) = q^2 * p^r := by
  simp only [Axis,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_two]

variable {q p : ℕ} [NeZero q] [NeZero p] [Fintype ((ZMod q)ˣ)] {ζ η : ℂ}

theorem lower (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (hq : 0 < q) (hz : IsPrimitiveRoot ζ q) (qzero : (q : ZMod q) = 0)
    (rep : ∀ t : ZMod q, (t.val : ZMod q) = t) (two : (2 : ZMod q) ≠ 0) (r : ℕ) :
    (Fintype.card ((ZMod q)ˣ))^2 * (Fintype.card ((ZMod q)ˣ) - 2) * (p^r)^2 ≤
      gap (H q p r ζ η) := by
  have e := complex_rank χ ρ rep two r
  have a := rational_dim χ ρ hq hz qzero r
  have b := real_dim q p r ζ η
  unfold gap
  have k := (Nat.add_le_add_right a _).trans (e.trans b)
  have sub := Nat.sub_le_sub_right k (rational (H q p r ζ η))
  rw [Nat.add_sub_cancel_left] at sub
  exact sub

theorem bounds (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (hq : 0 < q) (hz : IsPrimitiveRoot ζ q) (qzero : (q : ZMod q) = 0)
    (rep : ∀ t : ZMod q, (t.val : ZMod q) = t) (two : (2 : ZMod q) ≠ 0) (v : Miss q) :
    Fintype.card ((ZMod q)ˣ) * (Fintype.card ((ZMod q)ˣ) - 3) ≤ gap (H q p 0 ζ η) ∧
    ∀ r : ℕ, Fintype.card (Axis q p r) = q^2 * p^r ∧
      (q^2 * p^r)^2 ≤ q^4 * gap (H q p r ζ η) ∧
      gap (H q p r ζ η) ≤ q^4 * (q^2 * p^r)^2 := by
  constructor
  · let M := Fintype.card ((ZMod q)ˣ)
    have m : 0 < M := Fintype.card_pos
    have x : M ≤ M^2 := by
      simpa only [pow_two,mul_one] using Nat.mul_le_mul_left M (show 1 ≤ M from m)
    have y : M-3 ≤ M-2 := Nat.sub_le_sub_left (by decide : 2 ≤ 3) M
    have k := lower χ ρ hq hz qzero rep two 0
    rw [pow_zero,one_pow,mul_one] at k
    exact (Nat.mul_le_mul_right (M-3) x).trans ((Nat.mul_le_mul_left (M^2) y).trans k)
  · intro r
    refine ⟨axis_size q p r,?_,?_⟩
    · have a := rational_dim χ ρ hq hz qzero r
      have b := real_dim q p r ζ η
      have le : finrank ℂ ↥(Once q p r ζ η) - finrank ℂ ↥(Every q p r ζ η) ≤
          gap (H q p r ζ η) := by
        unfold gap
        exact (Nat.sub_le_sub_right b _).trans (Nat.sub_le_sub_left a _)
      exact (complex_uniform χ ρ rep two v r).trans (Nat.mul_le_mul_left _ le)
    · have t := ceiling (H q p r ζ η)
      rw [axis_size] at t
      have pos : 1 ≤ q^4 := pow_pos hq _
      exact t.trans (by simpa only [one_mul] using Nat.mul_le_mul_right ((q^2*p^r)^2) pos)

end BHT11Direct.Ground
