module

public import BHT11DirectResponse

import BHT11DirectOrdered
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Sectors
open BHT11Levels (Axis)
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

theorem response_add (ζ η : ℂ) (n : ℕ) (X Y : Surface q p r) (i t : Axis q p r) :
    response ζ η n (X+Y) i t = response ζ η n X i t + response ζ η n Y i t := by
  unfold response
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let C := H q p r ζ η i j ^ n * conj (H q p r ζ η t j ^ n)
  change C * (X i j + Y i j - (X t j + Y t j)) = C * (X i j - X t j) + C * (Y i j - Y t j)
  ring

theorem response_smul (ζ η : ℂ) (n : ℕ) (c : ℂ) (X : Surface q p r)
    (i t : Axis q p r) :
    response ζ η n (c • X) i t = c * response ζ η n X i t := by
  unfold response
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let C := H q p r ζ η i j ^ n * conj (H q p r ζ η t j ^ n)
  change C * (c * X i j - c * X t j) = c * (C * (X i j - X t j))
  ring

/-- Literal ordered row equations on BHT11Direct.H. No reference to coefficient spaces. -/
@[expose] def rows (ζ η : ℂ) (p r : ℕ) [NeZero p] (n : (ZMod q)ˣ → ℕ)
    (test : (ZMod q)ˣ → Prop) : Submodule ℂ (Surface q p r) where
  carrier := {X | ∀ u, test u → ∀ i t, i ≠ t → response ζ η (n u) X i t = 0}
  zero_mem' := by
    intro u _ i t _
    simp [response,summand]
  add_mem' := by
    intro X Y hx hy u hit i t ne
    rw [response_add,hx u hit i t ne,hy u hit i t ne,add_zero]
  smul_mem' := by
    intro c X hx u hit i t ne
    rw [response_smul,hx u hit i t ne,mul_zero]

theorem measured (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (n : (ZMod q)ˣ → ℕ) (test : (ZMod q)ˣ → Prop)
    (hn : ∀ u, test u → (n u : ZMod q) = (u : ZMod q)) (X : Surface q p r) :
    X ∈ rows ζ η p r n test ↔ fourier χ r X ∈ space ζ η ρ r test := by
  constructor
  · intro h u hit
    exact (ordered χ ρ u (n u) (hn u hit) X).mp (h u hit)
  · intro h u hit
    exact (ordered χ ρ u (n u) (hn u hit) X).mpr (h u hit)

/-- Restrict the block Fourier equivalence to the chosen row equations and transport laws. -/
def restriction (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (n : (ZMod q)ˣ → ℕ) (test : (ZMod q)ˣ → Prop)
    (hn : ∀ u, test u → (n u : ZMod q) = (u : ZMod q)) (r : ℕ) :
    ↥(rows ζ η p r n test) ≃ₗ[ℂ] ↥(space ζ η ρ r test) where
  toFun X := ⟨fourier χ r X.val,(measured χ ρ n test hn X.val).mp X.property⟩
  invFun Y := ⟨assemble χ Y.val,by
    apply (measured χ ρ n test hn (assemble χ Y.val)).mpr
    change extract χ (assemble χ Y.val) ∈ space ζ η ρ r test
    rw [extract_assemble]
    exact Y.property⟩
  left_inv X := Subtype.ext (assemble_extract χ X.val)
  right_inv Y := Subtype.ext (extract_assemble χ Y.val)
  map_add' X Y := Subtype.ext (map_add (fourier χ r) X.val Y.val)
  map_smul' c X := Subtype.ext (map_smul (fourier χ r) c X.val)

end BHT11Direct.Sectors
