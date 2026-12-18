module

public import ConductorDescent.Interval.Small.Eight.FinalRows
import ConductorDescent.Interval.TriangleLists
import ConductorDescent.Interval.Realization

/-!
# Turning balanced multiplicities into disjoint triangles
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}
variable {n : ℕ}


theorem triangles (hk : k ≠ 0) (legal : AllLetters k X) (bal : Triangles.Balanced X)
    (mass : X.card = n * 3) :
    ∃ c : Fin n → ℂ, (∀ i, c i ∈ roots k) ∧ X = ∑ i, cycleBag 3 (c i) := by
  induction n generalizing X with
  | zero =>
    have z : X = 0 := Multiset.card_eq_zero.mp (by omega)
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp [z]⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
    have nz := letter_ne_zero hk (legal a ha)
    have pp : Nat.Prime 3 := by decide
    have sub : cycleBag 3 a ≤ X := by
      apply Multiset.le_iff_count.mpr
      intro z
      rw [Triangles.cycle_multiplicity pp nz]
      split
      · rename_i eq
        rw [bal z a eq]
        exact Multiset.count_pos.mpr ha
      exact Nat.zero_le _
    obtain ⟨Y,e⟩ := exists_add_of_le sub
    have h : Triangles.Balanced Y := by
      intro x y eq
      have b := bal x y eq
      rw [e,Multiset.count_add,Multiset.count_add,Triangles.balanced_triangle nz _ _ eq] at b
      exact Nat.add_left_cancel b
    have cap : Y.card = n * 3 := by
      rw [e,Multiset.card_add,card_cycleBag] at mass
      omega
    have rest : AllLetters k Y := by
      intro z hz
      exact legal z (by rw [e]; exact Multiset.mem_add.mpr (.inr hz))
    obtain ⟨c,good,eq⟩ := ih rest h cap
    refine ⟨Fin.cons a c,?_,?_⟩
    · intro i
      refine Fin.cases (legal a ha) (fun j => ?_) i
      rw [Fin.cons_succ]
      exact good j
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,e,eq]

theorem split_balanced (hk : k ≠ 0) (legal : IsRow k A) (bal : Triangles.Balanced (rowBag A))
    (size : Fintype.card G = n * 3) : SplitsIntoCycles n 3 A := by
  obtain ⟨c,good,eq⟩ := triangles hk (letters_rowBag _ legal) bal
    ((card_rowBag A).trans size)
  exact realize_cycles (by decide) c (fun i => Complex.norm_eq_one_of_pow_eq_one (good i) hk) eq

end ConductorDescent.Interval.Small.EightSites
