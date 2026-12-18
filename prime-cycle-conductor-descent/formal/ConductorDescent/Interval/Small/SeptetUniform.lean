module

public import ConductorDescent.Interval.Small.SeptetPowers
import ConductorDescent.SmallNorm.SixSevenths
import ConductorDescent.SmallNorm.LagValues
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Splitting

/-!
# A vanishing family of at most six residual phases
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

private theorem all_or_none (ko : Odd k) (least : 3 = k.minFac)
    (n : Fintype.card G = 7) (f : G → ℂ)
    (point : ∀ t ≠ 1, f t = 0 ∨ f t ∈ roots k)
    (symm : ∀ t, f t⁻¹ = star (f t)) (zero : ∑ t ∈ univ.erase 1, f t = 0) :
    (∀ t ≠ 1, f t = 0) ∨ (∀ t ≠ 1, f t ≠ 0) := by
  let S := univ.filter fun t => t ≠ 1 ∧ f t ≠ 0
  have mem (t) : t ∈ S ↔ t ≠ 1 ∧ f t ≠ 0 := by simp [S]
  have sub : S ⊆ univ.erase 1 := fun t ht => mem_erase.mpr ⟨((mem t).mp ht).1, mem_univ _⟩
  have even : 2 ∣ S.card := by
    unfold S
    rw [card_filter]
    apply even_inverse (by rw [n]; decide)
    · simp
    intro t
    simp [symm]
  have eq : ∑ t ∈ S, f t = 0 :=
    (sum_subset sub fun t ht h => by
      by_contra ne
      exact h ((mem _).mpr ⟨(mem_erase.mp ht).1, ne⟩)).trans zero
  by_cases empty : S = ∅
  · exact .inl fun t ne => by
      by_contra nz
      have := (mem t).mpr ⟨ne, nz⟩
      simp [empty] at this
  right
  have pos := card_pos.mpr (ne_empty_iff_nonempty.mp empty)
  have eq' : S = univ.erase 1 := by
    by_contra ne
    have bound := card_lt_card (ssubset_of_subset_of_ne sub ne)
    rw [card_erase_of_mem (mem_univ _), card_univ, n] at bound
    have letters : AllLetters k (S.val.map f) := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hz
      obtain ⟨a, b⟩ := (mem t).mp ht
      exact (point t a).resolve_left b
    have len : (S.val.map f).card = S.card := Multiset.card_map _ _
    have cy := cycles_below_threshold ko.pos letters
      (below_threshold ko least (.inl ⟨rfl, by omega⟩)) eq
    obtain ⟨i, hi⟩ := Cycles.odd_of_short ko cy (by omega) (by omega)
    omega
  intro t ne
  exact ((mem _).mp (by rw [eq']; exact mem_erase.mpr ⟨ne, mem_univ _⟩ : t ∈ S)).2

/-- Each nonidentity lag admits the same four cycle lengths. -/
@[expose]
def Pattern (k q : ℕ) (A B : G → ℂ) : Prop :=
  ∀ t ≠ 1, Lag k q (rowBag (correctedList A B t))

theorem uniform (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 7)
    (pair : (A, B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B) :
    Pattern k 5 A B ∨ Pattern k 7 A B := by
  let f := lagValue 7 0 A B
  have dv : 3 ∣ k := least.symm ▸ Nat.minFac_dvd _
  have a (t) (v : Lag k 5 (rowBag (correctedList A B t))) : f t = 0 := by
    simp [f, lagValue, v.no_seventh dv]
  have b (t) (v : Lag k 7 (rowBag (correctedList A B t))) : f t ∈ roots k := v.seventh dv
  have both (t) (ne : t ≠ 1) : f t = 0 ∨ f t ∈ roots k :=
    (lag ko least n pair l r ne).imp (a t) (b t)
  have zero : ∑ t ∈ univ.erase 1, f t = 0 := by
    have sl := l.seventh n
    have sr := r.seventh n
    have all := power_total ko.pos pair.1 pair.2.1 7
    dsimp only at sl sr all
    rw [sl, sr, show (1 : ℂ) + 1 - 2 = 0 by norm_num] at all
    simp only [f, lagValue, Nat.cast_zero, sub_zero, div_eq_mul_inv, ← sum_mul, all, zero_mul]
  rcases all_or_none ko least n f both (inverse_value _ _ _ _) zero with h | h
  · exact .inl fun t ne => (lag ko least n pair l r ne).resolve_right fun x =>
      letter_ne_zero ko.pos.ne' (b t x) (h t ne)
  exact .inr fun t ne => (lag ko least n pair l r ne).resolve_left fun x => h t ne (a t x)

end ConductorDescent.Interval.Small.Septet
