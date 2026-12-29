module

import BHT1LiteralGram

public import BHP12ModelChange
public import BHP12CoupledGram
public import BHC5Rectangle
public import BHC5RationalRows

public section

/- Ordinary monomial equivalence on the two actual ordered axes.
   Row and column phases are arbitrary unit complex numbers. -/
noncomputable section

namespace Butson.DirectionLaw.Optimizer.Monomial
open Butson.FourierLetter Butson.SheetMeasure
open Modes Modes.Quintic
open scoped ComplexConjugate
local notation "Z" => (ZMod 5)
/-- Complex matrices whose row and column sites are pairs of quintic residues. -/
abbrev Board := Matrix (Axis 5) (Axis 5) ℂ

/-- Order-25 seed evaluated at the standard primitive fifth root. -/
@[expose] def board (π : Family 5) : Board := seed (positive 5) π

/-- Equivalence by independent row and column permutations and unit phase factors. -/
@[expose] def Ordinary (H K : Board) : Prop :=
  ∃ (R C : Equiv.Perm (Axis 5)) (a b : Axis 5 → ℂ),
    (∀ i, a i * conj (a i) = 1) ∧ (∀ j, b j * conj (b j) = 1) ∧
    ∀ i j, K i j = a i * b j * H (R i) (C j)

private theorem phase_flat (r : Z) :
    tone (positive 5) r * conj (tone (positive 5) r) = 1 := by
  have h := seed_balanced.flat (0,r) (0,1)
  simpa only [seed,Matrix.of_apply,expo,mul_one,zero_mul,add_zero] using h

theorem ordinary_of_related {π τ : Family 5} (h : Related π τ) :
    Ordinary (board π) (board τ) := by
  obtain ⟨σ,A,B,c,b,e⟩ := h
  refine ⟨row σ A,col A B c,
    fun i => tone (positive 5) (-(A.inv*i.2*B)),
    fun j => tone (positive 5) (b j.2*j.1),
    fun _ => phase_flat _,fun _ => phase_flat _,?_⟩
  exact product_map π τ σ A B c b (positive_primitive 5) e

/-- Normalized rectangle operator of the specified unit twist of the block matrix. -/
@[expose] def part (π : Family 5) (u : Zˣ) : Matrix (Cell 5) (Cell 5) ℂ :=
  rectangle (Cyclo.twist (board π) u)

open Butson.TensorScale.Literal renaming flat_power → power_flat

/-- Transport a pair of indices by the given row and column permutations. -/
private def sites (R C : Equiv.Perm (Axis 5)) : Equiv.Perm (Cell 5) where
  toFun z := (R z.1,C z.2)
  invFun z := (R.symm z.1,C.symm z.2)
  left_inv z := by
    change (R.symm (R z.1),C.symm (C z.2)) = z
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  right_inv z := by
    change (R (R.symm z.1),C (C.symm z.2)) = z
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem rectangular {π τ : Family 5} (h : Ordinary (board π) (board τ)) :
    ∃ P : Equiv.Perm (Cell 5), ∀ (u : Zˣ) (i j : Cell 5),
      part τ u i j = part π u (P i) (P j) := by
  obtain ⟨R,C,a,b,ha,hb,e⟩ := h
  refine ⟨sites R C,?_⟩
  intro u x y
  -- Natural powers on the entries, not an automorphism on arbitrary phases.
  let n := u.val.val
  have read (i j : Axis 5) : Cyclo.twist (board τ) u i j =
      a i ^ n * b j ^ n * Cyclo.twist (board π) u (R i) (C j) := by
    change board τ i j ^ n = a i ^ n * b j ^ n * board π (R i) (C j) ^ n
    rw [e,mul_pow,mul_pow]
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  change part τ u (i,j) (k,l) = part π u (R i,C j) (R k,C l)
  trans (a i ^ n * conj (a i ^ n)) * (a k ^ n * conj (a k ^ n)) *
    (b j ^ n * conj (b j ^ n)) * (b l ^ n * conj (b l ^ n)) *
    part π u (R i,C j) (R k,C l)
  · simp only [part,rectangle,Matrix.of_apply,read,map_mul]
    ring
  · rw [power_flat (ha i),power_flat (ha k),power_flat (hb j),power_flat (hb l)]
    simp only [one_mul]

end Butson.DirectionLaw.Optimizer.Monomial
