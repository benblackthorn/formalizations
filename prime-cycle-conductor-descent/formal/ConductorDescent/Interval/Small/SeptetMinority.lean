module

public import ConductorDescent.Interval.Small.SeptetNegativeShape
import ConductorDescent.Interval.Small.SeptetTripleCounts
import ConductorDescent.Interval.Small.Cancellation

/-!
# A shift without agreements would force few repeated letters
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


omit [Group G] in
theorem large_block (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (h : Double k 3 3 A) (small : ∀ z, powerCount m z (rowBag A) ≤ 3) :
    score m A = 19 ∧ Triples m 2 A := by
  obtain ⟨a, ha, b, hb, eq⟩ := h.plus (by omega)
  have x := small (a ^ m)
  have y := small (b ^ m)
  rw [positive_counts tm eq] at x y
  have xa : a ^ m ≠ 1 := by intro e; simp [e] at x; omega
  have yb : b ^ m ≠ 1 := by intro e; simp [e] at y; omega
  have diff : a ^ m ≠ b ^ m := by intro e; simp [e] at x
  have z : score m A = 19 := by
    simpa [xa, yb, diff] using positive_score hk tm ha hb eq
  rcases positive_shape hk n tm h with good|⟨g,_⟩|⟨g,_⟩|g
  · exact good
  all_goals omega

theorem minority (hk : 0 < k) (n : Fintype.card G = 7) (row : IsRow k A)
    (tm : 3 ∣ m) (pm : ¬5 ∣ m) (pow : ∀ x, (A x ^ m) ^ 5 = 1) (h : Row k A)
    (none : powerCount m 1 (products t A) = 0) :
    (score m A = 19 ∧ Triples m 2 A) ∨ (score m A = 13 ∧ Triples m 1 A) := by
  have small (z) : powerCount m z (rowBag A) ≤ 3 := by
    have := overlap_bound hk.ne' row m z t
    omega
  rcases h with p|u
  · exact .inl (large_block hk n tm p small)
  rcases negative_shape hk n tm pm pow u with ⟨j,tri,_⟩|⟨_,z,w⟩
  · exact .inr ⟨j,tri⟩
  have := small z
  omega

private theorem some_eight (hk : 0 < k) (n : Fintype.card G = 7)
    (l : IsRow k A) (r : IsRow k B)
    (counts : ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 2 ∨
      powerCount m 1 (rowBag (correctedList A B t)) = 8)
    (lo : 14 < score m A + score m B) :
    ∃ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 8 := by
  by_contra! no
  have all (t : G) (ne : t ≠ 1) := (counts t ne).resolve_right (no t ne)
  have eq := base_total hk l r m
  rw [sum_congr rfl (fun t ht => all t (mem_erase.mp ht).1), sum_const,
    card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul, ← score, ← score] at eq
  omega

theorem all_eight (hk : 0 < k) (n : Fintype.card G = 7)
    (pair : (A,B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 5 A B) (lay : Layer 5 m A B) (pm : ¬5 ∣ m) :
    ∀ t ≠ 1, powerCount m 1 (rowBag (correctedList A B t)) = 8 := by
  have ha : IsRow k A := pair.1
  have hb : IsRow k B := pair.2.1
  have counts := fun t ne => base_five hk lay pm pair (h t ne)
  intro t ne
  rcases counts t ne with none|eight
  · exfalso
    rw [corrected_count] at none
    have a := minority (t := t) hk n ha lay.1 pm lay.2.1 l (by omega)
    have b := minority (t := t) hk n hb lay.1 pm lay.2.2.1 r (by omega)
    obtain ⟨j, _, sum⟩ := possible_totals hk n ha hb 2 counts
    rcases a with ⟨x,u⟩|⟨x,u⟩ <;> rcases b with ⟨y,v⟩|⟨y,v⟩
    · have ct := counts _ (double_ne n ne)
      rw [corrected_count] at ct
      have := u.limits hk n ha ne
      have := v.limits hk n hb ne
      omega
    · omega
    · omega
    obtain ⟨s,ns,more⟩ := some_eight hk n ha hb counts (by omega)
    rw [corrected_count] at more
    have := u.limits hk n ha ns
    have := v.limits hk n hb ns
    omega
  exact eight

end ConductorDescent.Interval.Small.Septet
