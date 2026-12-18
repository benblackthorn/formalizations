module

public import ConductorDescent.Interval.Small.Eleven.Traces
import ConductorDescent.SmallNorm.FourPowers

/-!
# Equal-sum columns of at most four terms, one with two marks and the other of length two
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem rigid (ho : Odd k) (left : AllLetters k X) (right : AllLetters k Y)
    (eq : X.sum = Y.sum) (marks : 2 ≤ X.count 1) (small : X.card ≤ 4)
    (pair : Y.card = 2) : X.card = 2 := by
  have bound := copies ho left right eq
  have mem : 1 ∈ X := Multiset.count_pos.mp (by omega)
  have hit : 1 ∈ Y := Multiset.count_pos.mp (by omega)
  obtain ⟨U,rfl⟩ := Multiset.exists_cons_of_mem mem
  obtain ⟨V,rfl⟩ := Multiset.exists_cons_of_mem hit
  rw [Multiset.card_cons] at pair small ⊢
  rw [Multiset.sum_cons,Multiset.sum_cons,add_right_inj] at eq
  have l : AllLetters k U := fun z hz => left z (Multiset.mem_cons.mpr (.inr hz))
  have r : AllLetters k V := fun z hz => right z (Multiset.mem_cons.mpr (.inr hz))
  have := singleton_length ho r l eq.symm (by omega)
  omega

theorem double_only (ho : Odd k) (left : AllLetters k X) (right : AllLetters k Y)
    (eq : X.sum = Y.sum) (marks : 2 ≤ X.count 1) (pair : X.card = 2)
    (small : Y.card ≤ 4) : Y.card = 2 := by
  have := copies ho left right eq
  exact rigid ho right left eq.symm (by omega) small pair

end ConductorDescent.Interval.Small.ElevenSites
