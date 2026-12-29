module

public import Cyc22ProductChart
public import Cyc22ProductMaps
public import Mathlib.Data.ZMod.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface
open scoped BigOperators Classical

/-- Product equation and sums of cyclic products of lengths one through 21. -/
@[expose] def cyclicRows22 : Set (MvPolynomial (ZMod 22) ℂ) :=
  {f | f = (∏ i : ZMod 22, MvPolynomial.X i) - 1 ∨
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧
      f = ∑ i : ZMod 22, ∏ a ∈ Finset.range k, MvPolynomial.X (i + (a : ZMod 22))}

theorem cyclicRows22_range : cyclicRows22 = Set.range wordRel := by
  apply Set.ext
  intro f
  constructor
  · intro hf
    rcases hf with e | ⟨k, lo, hi, e⟩
    · refine ⟨0, ?_⟩
      rw [wordRel, ite_eq_left rfl]
      exact e.symm
    · refine ⟨(k : G), ?_⟩
      have v : (k : G).val = k :=
        ZMod.val_natCast_of_lt (show k < 22 from Nat.lt_succ_of_le hi)
      have nz : (k : G) ≠ 0 := by
        intro h
        have z := (ZMod.val_eq_zero (k : G)).mpr h
        rw [v] at z
        rw [z] at lo
        exact Nat.not_succ_le_zero 0 lo
      rw [wordRel, ite_eq_right nz, v]
      exact e.symm
  · rintro ⟨j, rfl⟩
    by_cases h : j = 0
    · exact Or.inl (by rw [wordRel, ite_eq_left h])
    · have hi : j.val < 22 := ZMod.val_lt j
      have nz : j.val ≠ 0 := fun z => h ((ZMod.val_eq_zero j).mp z)
      exact Or.inr ⟨j.val, Nat.pos_of_ne_zero nz, Nat.le_of_lt_succ hi,
        by rw [wordRel, ite_eq_right h]⟩

theorem cyclicRows22_ideal :
    Ideal.span cyclicRows22 = Ideal.span (Set.range wordRel) :=
  congrArg (fun S : Set (MvPolynomial (ZMod 22) ℂ) => Ideal.span S)
    cyclicRows22_range

/-- Equivalence of the length-22 word quotient and the central critical algebra. -/
@[expose] def cyclicRows22Equiv {q : ℂ} (hq : IsPrimitiveRoot q 22) :
    (MvPolynomial (ZMod 22) ℂ ⧸ Ideal.span cyclicRows22) ≃ₐ[ℂ] Critical q central := by
  rw [cyclicRows22_ideal]
  exact Cycle.equivalence hq

end Cyc22.LengthInterface
end
