module

public import Order25OrbitAffineUnion
public import Order25LinesTone
import Order25LinesEntries

public section

/- The translation chart uses the positive fifth root. Its character
   is evaluated on the original residues, not on a representative
   from the census. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
namespace Positive
open TransposeJoin
open scoped ComplexConjugate

/- The scalar, its primitivity and its conjugation law come from the
   line chart. The local name for the scalar leaves `fifth` for the character,
   which also records conjugation. -/
open LegendrePairs.Order25.Lines renaming
  fifth → positiveFifth, primitive → positive_primitive,
  conj_fifth → positive_conj

/-- Raise the positive primitive fifth root to the least nonnegative exponent. -/
@[expose]
noncomputable def phase (t : Five) : ℂ := positiveFifth ^ t.val

theorem phase_zero : phase 0 = 1 := by
  unfold phase
  rw [show (0 : Five).val = 0 by decide, pow_zero]

theorem phase_one : phase 1 = positiveFifth := by
  unfold phase
  rw [show (1 : Five).val = 1 by decide, pow_one]

theorem phase_add (x y : Five) : phase (x+y) = phase x * phase y := by
  have carry : ∀ a b : Five,
      a.val + b.val = (a+b).val ∨ a.val + b.val = (a+b).val + 5 := by decide
  unfold phase
  rw [← pow_add]
  rcases carry x y with h | h
  · rw [h]
  · rw [h, pow_add, positive_primitive.pow_eq_one, mul_one]

theorem phase_conj (x : Five) : conj (phase x) = phase (-x) := by
  have unit : phase x * phase (-x) = 1 := by
    rw [← phase_add, show x + -x = 0 by ring, phase_zero]
  have nz : phase x ≠ 0 := by
    intro h
    rw [h, zero_mul] at unit
    exact zero_ne_one unit
  calc
    _ = (phase x)⁻¹ := by
      unfold phase
      rw [map_pow, positive_conj, inv_pow]
    _ = (phase x)⁻¹ * (phase x * phase (-x)) := by rw [unit, mul_one]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ nz, one_mul]

/-- The complex fifth character with conjugation acting by reversal of exponents. -/
noncomputable def fifth : Fifth ℂ where
  χ := phase
  c := starRingEnd ℂ
  at_zero := phase_zero
  nontrivial := by
    rw [phase_one]
    exact positive_primitive.ne_one (by decide)
  add := phase_add
  neg := phase_conj

/-- The complex matrix entry obtained from the exponent at row i and column j. -/
@[expose]
noncomputable def value (A : Table) (i j : Site) := phase (A i j)

theorem entry_fifth (A : Table) (i j : Site) : value A i j ^ 5 = 1 := by
  unfold value phase
  rw [← pow_mul,mul_comm (A i j).val 5,pow_mul,positive_primitive.pow_eq_one,one_pow]

theorem unit_phase (x : Five) : phase x * conj (phase x) = 1 := by
  rw [phase_conj,← phase_add,add_neg_cancel,phase_zero]

/-- The complex rows are orthogonal and each has squared norm twenty-five. -/
@[expose]
def OriginalGram (A : Table) : Prop :=
  ∀ i k : Site, (∑ j : Site, value A i j * conj (value A k j)) =
    if i=k then (25 : ℂ) else 0

theorem gram_iff (A : Table) : OriginalGram A ↔ Rows fifth A := by
  constructor
  · intro h i k ne
    exact (h i k).trans (ite_eq_right ne)
  · intro h i k
    by_cases same : i=k
    · subst k
      rw [ite_eq_left rfl]
      have size : Fintype.card Site = 25 := by simp [Site,Five,ZMod.card]
      simp only [value,unit_phase,Finset.sum_const,Finset.card_univ,size,
        nsmul_eq_mul,mul_one,Nat.cast_ofNat]
    · rw [ite_eq_right same]
      exact h i k same

/-- The entries are fifth roots of unity and both Gram matrices are 25 times the identity. -/
@[expose]
def Butson (A : Table) : Prop :=
  (∀ i j : Site, value A i j ^ 5 = 1) ∧ OriginalGram A ∧ OriginalGram (T A)

theorem butson_iff (A : Table) : Butson A ↔ BH fifth A := by
  constructor
  · rintro ⟨_,h,k⟩
    exact ⟨(gram_iff A).mp h,(gram_iff (T A)).mp k⟩
  · rintro ⟨h,k⟩
    exact ⟨entry_fifth A,(gram_iff A).mpr h,(gram_iff (T A)).mpr k⟩

/-- Every class is an original Ordinary class, not an orbit under a
    group enlarged by transpose. No affine condition appears here. -/
@[expose]
def Eligible (q : OriginalClasses) : Prop :=
  ∃ A : Table, tag A=q ∧ Butson A ∧ (HasTranslation A ∨ HasColumn A) ∧ Ordinary (T A) A

/-- Transpose-stable ordinary Butson classes admitting a nontrivial row or column translation. -/
abbrev Positions := {q : OriginalClasses // Eligible q}

theorem eligible_iff (q : OriginalClasses) : Eligible q ↔ FixedInUnion fifth q := by
  simp only [Eligible,FixedInUnion,butson_iff]

/-- Identify the complex classes with those fixed in the union for the positive character. -/
noncomputable def identify : Positions ≃ UnionFixed fifth where
  toFun q := ⟨q.val,(eligible_iff _).mp q.property⟩
  invFun q := ⟨q.val,(eligible_iff _).mpr q.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate the eligible complex classes using the fixed classes of the translation union. -/
@[instance_reducible] noncomputable def table : Fintype Positions := by
  letI : Fintype (UnionFixed fifth) := unionTable fifth
  exact Fintype.ofEquiv (UnionFixed fifth) identify.symm

theorem original_fixed : @Fintype.card Positions table = 820 := by
  let : Fintype (UnionFixed fifth) := unionTable fifth
  let : Fintype Positions := table
  exact (Fintype.card_congr identify).trans (fixed_union_count fifth)

end Positive
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
