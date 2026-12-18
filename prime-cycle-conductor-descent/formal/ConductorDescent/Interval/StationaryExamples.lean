module

public import ConductorDescent.Statements.CyclicPairs
public import ConductorDescent.Statements.HeightData
import ConductorDescent.Applications.DigitCounts
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.DescentAndCounts

/-!
# A stationary ternary pair on eleven sites

Read the exponents on the cyclic group of order eleven. Number the
occurrences of each letter independently, starting with the added one.
Occurrences with the same number form a cycle.
-/

public section

namespace ConductorDescent.Examples

open Boundary

private abbrev Eleven := CyclicTime 11

private def digit (b : Bool) (x : Eleven) : Fin 3 :=
  if b then ![1,2,1,1,2,0,2,1,0,0,2] x.toAdd
  else ![0,0,1,2,1,2,2,1,1,2,0] x.toAdd

private def copyIndex (b : Bool) (x : Eleven) : Option (Fin 3) :=
  if b then ![none,none,some 0,some 1,some 0,some 0,some 1,some 2,some 1,some 2,some 2] x.toAdd
  else ![some 0,some 1,none,none,some 0,some 0,some 1,some 1,some 2,some 2,some 2] x.toAdd

private def address (b : Bool) (x : Option Eleven) : Option (Fin 3) × Fin 3 :=
  x.elim (none,0) fun i => (copyIndex b i, digit b i)

private theorem numbering : ∀ b, Function.Bijective (address b) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide +kernel

private theorem stationary (b : Bool) : CycleHeights 3 (powerRow (root 3) (digit b)) 0 0 := by
  have h := root_primitive 3 (by decide)
  let letters : Fin 3 ≃ ↥(roots 3) :=
    Equiv.ofBijective (fun i => ⟨root 3 ^ i.val, letter_pow h.pow_eq_one⟩)
      ⟨fun i j eq => Fin.ext (h.pow_inj i.isLt j.isLt (congrArg Subtype.val eq)), by
        rintro ⟨z,hz⟩
        obtain ⟨i,hi,eq⟩ := h.eq_pow_of_pow_eq_one hz
        exact ⟨⟨i,hi⟩,Subtype.ext eq⟩⟩
  let e := ((Equiv.ofBijective (address b) (numbering b)).trans
    ((Equiv.refl _).prodCongr letters)).symm
  refine ⟨e,rfl,?_⟩
  have point (y) : completedRow (powerRow (root 3) (digit b)) (e y) = y.2.val ∧
      (e y).elim 0 (0 : Eleven → ℤ) = y.1.elim 0 (0 : Fin 3 → ℤ) := by
    obtain ⟨i,rfl⟩ := e.symm.surjective y
    rw [e.apply_symm_apply]
    cases i with
    | none => exact ⟨(pow_zero (root 3)).symm,rfl⟩
    | some i =>
      refine ⟨rfl,?_⟩
      change (0 : ℤ) = (copyIndex b i).elim 0 (0 : Fin 3 → ℤ)
      cases copyIndex b i <;> rfl
  exact fun i z => point (i,z)

private theorem ternary_assignment :
    ∃ P ∈ normalizedPairs 3 (CyclicTime 11), P.1 ≠ P.2 ∧
      ∃ (U : SiteHeights (CyclicTime 11)) (a b : Fin 3 → ℤ),
        CycleHeights 3 P.1 U.1 a ∧ CycleHeights 3 P.2 U.2 b ∧ PreservesPooledLags P U := by
  have prim := root_primitive 3 (by decide)
  have pair := pair_of_digit_counts prim (by decide) (digit false) (digit true) 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨_, pair, ?_, 0, 0, 0, stationary false, stationary true, ?_⟩
  · intro h
    have bad := prim.pow_inj (digit false 1).isLt (digit true 1).isLt (congrFun h 1)
    exact (by decide : (digit false 1).val ≠ (digit true 1).val) bad
  intro z _ t
  simp [rephase]

/-- An example at order eleven with distinct normalized ternary rows and a lag-preserving
assignment in which all site and cycle heights are zero. -/
theorem stationary_at_eleven :
    ∃ P ∈ normalizedPairs 3 (CyclicTime 11), P.1 ≠ P.2 ∧
      ∃ (U : SiteHeights (CyclicTime 11)) (a b : Fin 3 → ℤ),
        CycleHeights 3 P.1 U.1 a ∧ CycleHeights 3 P.2 U.2 b ∧ PreservesPooledLags P U ∧
          U = 0 ∧ a = 0 ∧ b = 0 := by
  have size : Fintype.card (CyclicTime 11) = 4 * 3 - 1 := by
    rw [Fintype.card_multiplicative, ZMod.card]
  obtain ⟨P, pair, ne, U, a, b, left, right, pres⟩ := ternary_assignment
  exact ⟨P, pair, ne, U, a, b, left, right, pres,
    small_odd_rephasing 3 (CyclicTime 11) Nat.prime_three le_rfl (by decide) size
      P pair U a b left right pres⟩

end ConductorDescent.Examples
