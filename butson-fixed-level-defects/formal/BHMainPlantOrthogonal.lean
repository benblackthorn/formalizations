module

public import BHMainPlantCharacters
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators

public section

noncomputable section
namespace BHMain.Plant.Fourier
open scoped ComplexConjugate

variable {m : ℕ} {D : Type} [Fintype D] [DecidableEq D] [NeZero m] {ζ : ℂ}

/-- Translation by a fixed group element as a permutation of the summation index. -/
private def shift {X : Type} [AddCommGroup X] (b : X) : Equiv.Perm X where
  toFun x := b+x
  invFun x := -b+x
  left_inv := by
    intro x
    change -b+(b+x)=x
    rw [← add_assoc, neg_add_cancel, zero_add]
  right_inv := by
    intro x
    change b+(-b+x)=x
    rw [← add_assoc, add_neg_cancel, zero_add]

private theorem translated {X : Type} [Fintype X] [AddCommGroup X]
    (hz : IsPrimitiveRoot ζ m) (f : X → ZMod m) (b : X) (hit : f b ≠ 0)
    (add : ∀ x, f (b+x) = f b + f x) : (∑ x : X, phase ζ (f x)) = 0 := by
  have turn : phase ζ (f b) * (∑ x : X, phase ζ (f x)) = ∑ x : X, phase ζ (f x) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (shift b) _ _ ?_
    intro x
    change phase ζ (f b) * phase ζ (f x) = phase ζ (f (b+x))
    rw [add, phase_add hz]
  by_contra nz
  apply hit
  apply (phase_test hz _).mp
  exact mul_right_cancel₀ nz (turn.trans (one_mul _).symm)

theorem scalar_vanish (hz : IsPrimitiveRoot ζ m) {a : ZMod m} (ne : a≠0) :
    (∑ x : ZMod m, phase ζ (a*x)) = 0 := by
  refine translated hz (fun x => a*x) 1 ?_ ?_
  · simpa only [mul_one] using ne
  · exact fun x => mul_add a 1 x

theorem vector_vanish (hz : IsPrimitiveRoot ζ m) {b : Vec m D} (ne : b≠zeroV) :
    (∑ x : Vec m D, phase ζ (dot b x)) = 0 := by
  have ex : ∃ i, b i ≠ 0 := by
    by_contra none_hit
    apply ne
    funext i
    by_contra bad
    exact none_hit ⟨i,bad⟩
  obtain ⟨i,bi⟩ := ex
  let d : Vec m D := fun j => if j=i then 1 else 0
  refine translated hz (dot b) d ?_ ?_
  · have test : dot b d = b i := by
      unfold dot
      rw [Finset.sum_eq_single i]
      · simp [d]
      · intro j _ neq
        simp [d, neq]
      · simp
    rw [test]
    exact bi
  · exact fun x => dot_right b d x

theorem sum_vanish (hz : IsPrimitiveRoot ζ m) {a : Axis m D} (ne : a ≠ (0,zeroV)) :
    (∑ x : Axis m D, char ζ a x) = 0 := by
  have splitSum : (∑ x : Axis m D, char ζ a x) =
      (∑ z : ZMod m, phase ζ (a.1*z)) * (∑ y : Vec m D, phase ζ (dot a.2 y)) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, char, value, phase_add hz]
  rw [splitSum]
  by_cases e : a.1=0
  · have diffTail : a.2≠zeroV := fun t => ne (Prod.ext e t)
    rw [vector_vanish hz diffTail, mul_zero]
  · rw [scalar_vanish hz e, zero_mul]

theorem orthogonal (hz : IsPrimitiveRoot ζ m) (a b : Axis m D) :
    (∑ x : Axis m D, conj (char ζ a x) * char ζ b x) =
      if a=b then (Fintype.card (Axis m D) : ℂ) else 0 := by
  by_cases eq : a=b
  · rw [ite_eq_left eq]
    subst b
    have unit (x : Axis m D) : conj (char ζ a x) * char ζ a x = 1 := by
      rw [mul_comm]
      exact phase_unit hz _
    simp [unit]
  · rw [ite_eq_right eq]
    have ne : (b.1-a.1, diff b.2 a.2) ≠ ((0,zeroV) : Axis m D) := by
      intro e
      have p : b.1=a.1 := sub_eq_zero.mp (congrArg Prod.fst e)
      have q : b.2=a.2 := by
        funext i
        exact sub_eq_zero.mp (congrFun (congrArg Prod.snd e) i)
      exact eq (Prod.ext p.symm q.symm)
    rw [← sum_vanish hz ne]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [mul_comm]
    unfold char
    rw [← phase_sub hz]
    apply congrArg (phase ζ)
    simp only [value, dot_diff]
    ring

theorem volume_ne (m : ℕ) [NeZero m] (D : Type) [Fintype D] [DecidableEq D] :
    (Fintype.card (Axis m D) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

end BHMain.Plant.Fourier
end
