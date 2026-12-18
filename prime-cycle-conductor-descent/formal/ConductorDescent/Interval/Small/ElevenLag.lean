module

public import ConductorDescent.Interval.Small.ShortFives
public import ConductorDescent.SmallNorm.RatioTotals

/-!
# Two pentagons and two heptagons at each nonidentity lag
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

/-- The two pentagons and two heptagons of a corrected list at order eleven
when five is the least prime. -/
@[expose]
def FourAtEleven (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ a ∈ roots k, ∃ b ∈ roots k, ∃ c ∈ roots k, ∃ d ∈ roots k,
    X = cycleBag 5 a + cycleBag 5 b + (cycleBag 7 c + cycleBag 7 d)

private theorem twice (h : Uniform k q X) (pos : 0 < q) (size : X.card = 2 * q) :
    ∃ a ∈ roots k, ∃ b ∈ roots k, X = cycleBag q a + cycleBag q b := by
  obtain ⟨j, len, f, hf, eq⟩ := multipliers h
  obtain rfl : j = 2 := Nat.eq_of_mul_eq_mul_right pos (len.symm.trans size)
  exact ⟨f 0, hf 0, f 1, hf 1, eq.trans (Fin.sum_univ_two _)⟩

theorem row_eleven (ko : Odd k) (least : 5 = k.minFac)
    (n : Fintype.card G = 11) (row : IsRow k A) (s : rowSum A = -1 ∨ rowSum A = 1) :
    Double k 5 5 A ∨ Double k 5 7 A := by
  obtain ⟨q, r, h, l, u⟩ := short_row ko least (.inl n) row s
  have := h.sorted
  have := h.total
  obtain rfl : q = 5 := by omega
  rcases u with rfl | rfl
  · exact .inl h
  exact .inr h

variable [Group G]

theorem lag_eleven (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (left : Cover 35 2 1 (rowBag A))
    (right : Cover 35 2 1 (rowBag B)) (t : G) (ne : t ≠ 1) :
    FourAtEleven k (rowBag (correctedList A B t)) := by
  obtain ⟨S, T, eq, l, r⟩ := lag35 ko least (by omega) pair left right t ne
  have len := corrected_length A B t
  rw [eq, Multiset.card_add] at len
  obtain ⟨i, si, _⟩ := multipliers l
  obtain ⟨j, sj, _⟩ := multipliers r
  obtain ⟨a, ha, b, hb, rfl⟩ := twice l (by decide) (by omega)
  obtain ⟨c, hc, d, hd, rfl⟩ := twice r (by decide) (by omega)
  exact ⟨a, ha, b, hb, c, hc, d, hd, eq⟩

private theorem no_ratio_at_one (hk : 0 < k) (row : IsRow k A) (ne : z ≠ 1) (q : ℕ) :
    powerCount q z (products 1 A) = 0 := by
  have one (x) : A x * star (A x) = 1 := by
    rw [star_eq_inv hk.ne' (row x), mul_inv_cancel₀ (letter_ne_zero hk.ne' (row x))]
  simp only [products, powerCount_row, mul_one, one, one_pow, ite_eq_right ne.symm, sum_const_zero]

theorem count_nonidentity (hk : 0 < k) (l : IsRow k A) (r : IsRow k B)
    (nz : z ≠ 0) (ne : z ≠ 1) (q : ℕ) :
    ∑ t ∈ univ.erase 1, powerCount q z (rowBag (correctedList A B t)) =
      links q z (rowBag A) (rowBag A) + links q z (rowBag B) (rowBag B) := by
  simp only [corrected_power, ite_eq_right ne.symm, zero_add, sum_add_distrib]
  rw [← links_total hk l nz, ← links_total hk r nz,
    ← sum_erase_add _ (fun t => powerCount q z (products t A)) (mem_univ 1),
    ← sum_erase_add _ (fun t => powerCount q z (products t B)) (mem_univ 1),
    no_ratio_at_one hk l ne, no_ratio_at_one hk r ne, add_zero, add_zero]

end ConductorDescent.Interval.Small
