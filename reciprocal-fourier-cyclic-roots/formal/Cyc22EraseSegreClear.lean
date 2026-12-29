module

public import Cyc22EraseSegreGrade

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {q : ℂ}

/-- The exponent is chosen afresh for each polynomial. No totalDegree
    hypothesis and no division in a chart with a zero coordinate. -/
theorem clear_degree (z : Index) (E : TimeWords →ₐ[ℂ] Critical q central)
    (ratios : ∀ y : Index, E (MvPolynomial.X y) * Z q z = Z q y)
    (P : TimeWords) : ∃ n : ℕ, Degree q n (E P * Z q z ^ n) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    change Degree q 0 (E (algebraMap ℂ TimeWords c) * Z q z ^ 0)
    rw [E.commutes,pow_zero,mul_one]
    exact Degree.scalar q c
  | add f g hf hg =>
    obtain ⟨m,hm⟩ := hf
    obtain ⟨n,hn⟩ := hg
    refine ⟨m+n,?_⟩
    rw [map_add,add_mul]
    apply Degree.add
    · rw [pow_add,← mul_assoc]
      exact hm.mul (letter_power q z n)
    · rw [Nat.add_comm m n,pow_add,← mul_assoc]
      exact hn.mul (letter_power q z m)
  | mul_X f y hf =>
    obtain ⟨n,hn⟩ := hf
    refine ⟨n+1,?_⟩
    have eqn : E (f * MvPolynomial.X y) * Z q z ^ (n+1) =
        (E f * Z q z ^ n) * Z q y := by
      rw [map_mul,pow_succ,← ratios y,mul_mul_mul_comm]
    rw [eqn]
    exact hn.mul (letter q y)

theorem drop_slot (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (z : Index) : ∃ n : ℕ, Degree q n (Z q z ^ (n+1)) := by
  obtain ⟨E,P,read,ratios⟩ := slot_equation hq rad k₀ z
  obtain ⟨n,h⟩ := clear_degree z E ratios P
  rw [read,← pow_succ'] at h
  exact ⟨n,h⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
