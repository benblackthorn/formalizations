module

public import ConductorDescent.Interval.Small.SeptetPositiveShape
import ConductorDescent.Interval.StrictRatios

/-!
# A heptagon gives seven labels when seven does not divide the exponent
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


private theorem few (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (h : Double k 3 3 A) (ne : score m A ≠ 19) : Cover m 2 0 (rowBag A) := by
  obtain ⟨a, ha, b, hb, eq⟩ := h.plus (by omega)
  have s := positive_score hk tm ha hb eq
  have both : ∃ z, (a ^ m = 1 ∨ a ^ m = z) ∧ (b ^ m = 1 ∨ b ^ m = z) := by
    by_cases x : a ^ m = 1
    · exact ⟨b ^ m, .inl x, .inr rfl⟩
    by_cases y : b ^ m = 1
    · exact ⟨a ^ m, .inr rfl, .inl y⟩
    by_cases e : a ^ m = b ^ m
    · exact ⟨b ^ m, .inr e, .inr rfl⟩
    exact (ne (by simpa [x,y,e] using s)).elim
  obtain ⟨z,x,y⟩ := both
  apply cover_image
  have sub : powerImage m (rowBag A) ⊆ ({1,z} : Finset ℂ) := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hw)
    rw [eq] at hu
    simp only [Multiset.mem_add,Multiset.mem_singleton] at hu
    simp only [mem_insert,mem_singleton]
    rcases hu with h|h|h
    · exact .inl (by rw [h, one_pow])
    · rwa [constant (by decide) tm h]
    rwa [constant (by decide) tm h]
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by simp))

variable [Group G]

theorem uses_three (hk : 0 < k) (n : Fintype.card G = 7)
    (l : IsRow k A) (r : IsRow k B) (a : Double k 3 3 A) (b : Double k 3 3 B)
    (tm : 3 ∣ m) (pm : ¬7 ∣ m) (h : Lag k 7 (rowBag (correctedList A B t))) :
    score m A = 19 ∨ score m B = 19 := by
  by_contra! no
  have c := (few hk n tm a no.1).corrected (few hk n tm b no.2) hk.ne' l r t
  obtain ⟨dvd, u, _, v, _, w, _, d, hd, eq⟩ := h
  have sub : cycleBag 7 d ≤ rowBag (correctedList A B t) := by
    rw [eq]
    exact (Multiset.le_add_left ..).trans (Multiset.le_add_left ..)
  obtain ⟨D, small, bound⟩ := c.sub sub
  have := mass_cycle hk.ne' hd (by decide) dvd pm D
  rw [card_cycleBag] at bound
  omega

end ConductorDescent.Interval.Small.Septet
