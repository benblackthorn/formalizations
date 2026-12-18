module

public import ConductorDescent.Interval.FibreCuts
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Four quotient points

Two successive central involutions give the required quotient.
Either group of order four can be read as two pairs of points
`(1,a)` and `(b,ab)`, with the square of `b` in the first pair.
-/

public section

namespace ConductorDescent.Interval.Dyadic

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G]

private theorem half {n : ℕ} (h : Fintype.card G = 2^(n+1)) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Fintype Q) (π : G →* Q),
      Function.Surjective π ∧ Fintype.card Q = 2^n := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have card : Nat.card G = 2^(n+1) := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨d, pos, size⟩ := IsPGroup.card_center_eq_prime_pow card (by omega)
  obtain ⟨H,hH,sub⟩ := Sylow.exists_subgroup_card_pow_prime_le (n := 1)
    (by decide : Nat.Prime 2) (Subgroup.center G) (by rw [size]; exact pow_dvd_pow 2 pos)
  have normal : H.Normal := Subgroup.normal_of_le_center sub
  let : Fintype (G ⧸ H) := Fintype.ofFinite _
  refine ⟨G ⧸ H,inferInstance,inferInstance,QuotientGroup.mk' H,
    QuotientGroup.mk'_surjective H,?_⟩
  have e := H.card_eq_card_quotient_mul_card_subgroup
  rw [card,hH,pow_succ,Nat.card_eq_fintype_card] at e
  omega

theorem quotient (n : Fintype.card G = 16) :
    ∃ (Q : Type u) (_ : CommGroup Q) (_ : Fintype Q) (π : G →* Q),
      Function.Surjective π ∧ Fintype.card Q = 4 := by
  obtain ⟨H,_,_,π,p,h⟩ := half (n := 3) n
  obtain ⟨Q,_,_,ρ,r,q⟩ := half (n := 2) h
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let : CommGroup Q :=
    IsPGroup.commGroupOfCardEqPrimeSq (show Nat.card Q = 2^2 by rwa [Nat.card_eq_fintype_card])
  exact ⟨Q,inferInstance,inferInstance,ρ.comp π,r.comp p,q⟩

variable {Q : Type u} [CommGroup Q] [Fintype Q]

/-- An order-two generator and a point in the other coset. -/
structure Points (a b : Q) (cyclic : Bool) : Prop where
  left : a ≠ 1
  right : b ≠ 1
  square : a * a = 1
  step : b * b = if cyclic then a else 1
  sum : ∀ f : Q → ℕ, ∑ y, f y = (f 1 + f a) + (f b + f (a*b))

theorem points (n : Fintype.card Q = 4) : ∃ a b : Q, ∃ p, Points a b p := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨a,h⟩ := exists_prime_orderOf_dvd_card (G := Q) 2 (by rw [n]; decide)
  have a1 : a ≠ 1 := by intro e; simp [e] at h
  have a2 : a * a = 1 := by rw [← sq,← h,pow_orderOf_eq_one]
  obtain ⟨b,hb⟩ := exists_mem_notMem_of_card_lt_card
    (s := ({1,a} : Finset Q)) (t := univ) (by simp [n,Ne.symm a1])
  have b1 : b ≠ 1 := fun e => hb.2 (by simp [e])
  have ba : b ≠ a := fun e => hb.2 (by simp [e])
  have ab1 : a*b ≠ 1 := by
    intro e
    exact ba (mul_left_cancel (e.trans a2.symm))
  have aba : a*b ≠ a := by simpa using b1
  have abb : a*b ≠ b := by simpa using a1
  let f : Fin 4 → Q := ![1,a,b,a*b]
  have inj : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;>
      simp [f,a1,b1,ba,ab1,aba,abb,Ne.symm]
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [Fintype.card_fin,n]⟩)
  have step : b*b = 1 ∨ b*b = a := by
    obtain ⟨j,hj⟩ := e.surjective (b*b)
    change f j = b*b at hj
    fin_cases j
    · exact Or.inl hj.symm
    · exact Or.inr hj.symm
    · exact False.elim (b1 (mul_right_cancel (b := b) (hj.symm.trans (one_mul b).symm)))
    exact False.elim (ba (mul_right_cancel hj.symm))
  have sm (g : Q → ℕ) : ∑ y, g y = (g 1 + g a) + (g b + g (a*b)) := by
    rw [← e.sum_comp g,Fin.sum_univ_four,add_assoc]
    rfl
  rcases step with l | r
  · exact ⟨a,b,false,a1,b1,a2,l,sm⟩
  exact ⟨a,b,true,a1,b1,a2,r,sm⟩

end ConductorDescent.Interval.Dyadic
