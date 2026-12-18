module

public import ConductorDescent.Interval.Small.SeptetTripleCounts
import ConductorDescent.Interval.Small.SeptetHeptagon
import ConductorDescent.Interval.Small.Cancellation

/-!
# Excluding a heptagon in every corrected lag
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


private theorem forced (n : Fintype.card G = 7) (hk : 0 < k)
    (l : IsRow k A) (r : IsRow k B) (a : Double k 3 3 A) (b : Double k 3 3 B)
    (h : Pattern k 7 A B) (lay : Layer 7 m A B) (pm : ¬7 ∣ m)
    (counts : ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 4 ∨
      powerCount m 1 (rowBag (correctedList A B t)) = 10) :
    score m A = 19 ∧ score m B = 19 ∧ Triples m 2 A ∧ Triples m 2 B := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have := uses_three hk n l r a b lay.1 pm (h t ne)
  obtain ⟨j, _, sum⟩ := possible_totals hk n l r 4 counts
  rcases positive_shape hk n lay.1 a with ⟨x, u⟩|⟨x,_⟩|⟨x,_⟩|x <;>
    rcases positive_shape hk n lay.1 b with ⟨y, v⟩|⟨y,_⟩|⟨y,_⟩|y <;>
    first | omega | exact ⟨x,y,u,v⟩

theorem no_heptagon (hk : 0 < k) (dv : 3 ∣ k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 7 A B) : False := by
  have ha : IsRow k A := pair.1
  have hb : IsRow k B := pair.2.1
  obtain ⟨a,b⟩ := positive hk dv n pair l r h
  obtain ⟨m, lay, pm⟩ := heptagon_layer hk dv n pair l r h
  have counts := fun t ne => base_seven hk lay pm pair (h t ne)
  obtain ⟨x,y,u,v⟩ := forced n hk ha hb a b h lay pm counts
  have all (t : G) (ne : t ≠ 1) :
      powerCount m 1 (rowBag (correctedList A B t)) = 4 := by
    have ct := counts t ne
    have cs := counts _ (double_ne n ne)
    rw [corrected_count] at cs ct ⊢
    have := u.limits hk n ha ne
    have := v.limits hk n hb ne
    omega
  have eq := base_total hk ha hb m
  rw [sum_congr rfl (fun t ht => all t (mem_erase.mp ht).1), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul, ← score, ← score, x, y] at eq
  contradiction

end ConductorDescent.Interval.Small.Septet
