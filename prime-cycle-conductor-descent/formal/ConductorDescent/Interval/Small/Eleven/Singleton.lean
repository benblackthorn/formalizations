module

public import ConductorDescent.Interval.Small.Eleven.Rigid
public import ConductorDescent.SmallNorm.MarkedProjection
import ConductorDescent.Boundary.Slices

/-!
# A column of length at most one at the prime eleven
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem short (ho : Odd k) (F : Fin 11 → Multiset ℂ)
    (legal : ∀ i, AllLetters k (F i)) (same : ∀ i j, (F i).sum = (F j).sum)
    (marks : 2 ≤ (F 0).count 1) (size : ∑ i, (F i).card = 24) :
    ∃ i, (F i).card < 2 := by
  by_contra! lower
  have small (i) : (F i).card ≤ 4 := by
    have total := sum_le_sum (s := univ.erase i) (fun j _ => lower j)
    rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,smul_eq_mul]
      at total
    rw [← add_sum_erase _ _ (mem_univ i)] at size
    omega
  obtain ⟨j,two⟩ : ∃ j, (F j).card = 2 := by
    by_contra! miss
    have big (j) : 3 ≤ (F j).card := by have := lower j; have := miss j; omega
    have total := sum_le_sum (s := univ) (fun j _ => big j)
    rw [size,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
    omega
  have first := rigid ho (legal 0) (legal j) (same _ _) marks (small 0) two
  have all (i) := double_only ho (legal 0) (legal i) (same 0 i) marks first (small i)
  simp only [all,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at size
  omega

theorem reduced (ho : Odd m) (cop : Nat.Coprime 11 m)
    (legal : AllLetters (11*m) X) (zero : X.sum = 0) (size : X.card = 24)
    (marks : 2 ≤ X.count 1) : OneCoefficient (11*m) 11 X := by
  have pp : Nat.Prime 11 := by decide
  obtain ⟨F,form,letters,same⟩ := split_coprime pp ho.pos cop legal zero
  rw [marks_in_first pp ho.pos cop F form letters] at marks
  exact from_short_column ho.pos pp cop F form letters same
    (short ho F letters same marks ((column_weight form).symm.trans size))

end ConductorDescent.Interval.Small.ElevenSites
