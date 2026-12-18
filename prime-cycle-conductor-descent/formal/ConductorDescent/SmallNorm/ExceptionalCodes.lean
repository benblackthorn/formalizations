module

public import ConductorDescent.SmallNorm.SplitFifteen
public import ConductorDescent.SmallNorm.MarkedBlocks
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.SmallNorm.Generators

/-!
# The exceptional inventory

The exception is a translate of a fixed set of fourteen exponents.
If one letter is a 105th root then so are all the others.
-/

public section

namespace ConductorDescent.SmallNorm.Time

open Boundary Finset

variable {ξ a : ℂ} {d k : ℕ} {D : Fin d → ℕ} {X : Multiset ℂ}

/-- Exponent offsets of the punctured seven-cycle and the two punctured pentagons. -/
@[expose]
def exceptionalOffsets : Multiset ℕ :=
  {15, 30, 45, 60, 75, 90, 56, 77, 98, 119, 91, 112, 133, 154}

/-- Codes for the exceptional configuration with center j. -/
@[expose]
def exceptionalCodes (j : Fin 105) : Multiset ℕ :=
  exceptionalOffsets.map (fun i => (j.val + i) % 105)

private theorem puncture_five (h : IsPrimitiveRoot ξ 105) (a : ℂ) :
    puncture 5 a = a * ξ ^ 21 ::ₘ a * ξ ^ 42 ::ₘ a * ξ ^ 63 ::ₘ a * ξ ^ 84 ::ₘ 0 := by
  apply (Multiset.cons_inj_right a).mp
  simp only [recover_puncture (by decide : Nat.Prime 5), Eight.array_five h, Multiset.singleton_add,
    Multiset.cons_add]
  rfl

private theorem exceptional_offsets (h : IsPrimitiveRoot ξ 105) (a : ℂ) :
    exceptional a = exceptionalOffsets.map (fun i => a * ξ ^ i) := by
  have s : puncture 7 a = a * ξ ^ 15 ::ₘ a * ξ ^ 30 ::ₘ a * ξ ^ 45 ::ₘ
      a * ξ ^ 60 ::ₘ a * ξ ^ 75 ::ₘ a * ξ ^ 90 ::ₘ 0 := by
    apply (Multiset.cons_inj_right a).mp
    simp only [recover_puncture (by decide : Nat.Prime 7), Eight.array_seven h,
      Multiset.singleton_add, Multiset.cons_add]
    rfl
  have t : puncture 3 a = a * ξ ^ 35 ::ₘ a * ξ ^ 70 ::ₘ 0 := by
    apply (Multiset.cons_inj_right a).mp
    simp only [recover_puncture (by decide : Nat.Prime 3), Eight.array_three h,
      Multiset.singleton_add, Multiset.cons_add]
    rfl
  rw [exceptional, s, t, punctures_cons, punctures_cons, puncture_five h, puncture_five h]
  simp only [exceptionalOffsets, mul_assoc, ← pow_add, Multiset.cons_add, zero_add, punctures,
    Multiset.map_zero, Multiset.sum_zero]
  rfl

theorem exceptional_inventory (h : IsPrimitiveRoot ξ 105)
    (small : ∀ i, D i < 105) (pos : 0 < d) (eq : X + marks ξ D = exceptional a) :
    (∃ j, codes ξ X + bag D = exceptionalCodes j) ∧ (powerImage 105 X).card ≤ 5 := by
  rw [exceptional_offsets h] at eq
  have label {z} (hz : z ∈ X + marks ξ D) : z ^ 105 = a ^ 105 := by
    rw [eq] at hz
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hz
    rw [mul_pow, pow_right_comm ξ, h.pow_eq_one, one_pow, mul_one]
  let i : Fin d := ⟨0, pos⟩
  have base : a ^ 105 = 1 :=
    (label (z := ξ ^ D i) (Multiset.mem_add.mpr (.inr
      (Multiset.mem_map_of_mem _ (mem_univ_val i))))).symm.trans (letter_pow h.pow_eq_one)
  obtain ⟨j, hj, rfl⟩ := h.eq_pow_of_pow_eq_one base
  constructor
  · refine ⟨⟨j, hj⟩, ?_⟩
    rw [← codes_marks h small, ← codes_add, eq, codes, Multiset.map_map]
    apply Multiset.map_congr rfl
    intro m _
    rw [Function.comp_apply, ← pow_add, ← mod_power h (j + m),
      code_exponent h (Nat.mod_lt _ (by decide))]
  apply le_trans _ (by decide : 1 ≤ 5)
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hy)
  exact (label (Multiset.mem_add.mpr (.inl hz))).trans
    (label (Multiset.mem_add.mpr (.inl hw))).symm

theorem completion_inventory (ho : Odd k) (three : 3 ∣ k) (h : IsPrimitiveRoot ξ 105)
    (l : AllLetters k X) (r : AllLetters k (marks ξ D)) (zero : X.sum + (marks ξ D).sum = 0)
    (small : ∀ i, D i < 105) (cubes : DistinctCubes D) (len : X.card + d ≤ 15) :
    (Blocks (codes ξ X + bag D) ∨ ∃ j, codes ξ X + bag D = exceptionalCodes j) ∧
      (powerImage 105 X).card ≤ 5 := by
  by_cases ex : ∃ a ≠ 0, X + marks ξ D = exceptional a
  · obtain ⟨a, _, eq⟩ := ex
    obtain ⟨i, _⟩ := cubes
    exact And.imp Or.inr id (exceptional_inventory h small (by have := i.isLt; omega) eq)
  have split := normal_split ho three (X := X + marks ξ D)
    (fun z hz => (Multiset.mem_add.mp hz).elim (l z) (r z)) (by rwa [Multiset.sum_add])
    (by rwa [Multiset.card_add, marks, card_rowBag, Fintype.card_fin])
    (fun a na eq => ex ⟨a, na, eq⟩)
  exact And.imp Or.inl id (marked_blocks ho h split len small cubes)

end ConductorDescent.SmallNorm.Time
