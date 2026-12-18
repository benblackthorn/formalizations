module

public import ConductorDescent.Interval.Small.SeptetLayer
import ConductorDescent.Interval.Small.OneDifference
import ConductorDescent.SmallNorm.PrimeChanges
import ConductorDescent.Interval.AssemblyBags

/-!
# At least two labels move
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- On a group of order seven let the mth powers form a nonconstant row of qth
roots, with q prime. If fewer than q labels occur and one of them is 1, each
nonidentity lag displays at least two distinct nonidentity ratios. -/
theorem moves (hk : 0 < k) (n : Fintype.card G = 7)
    (row : IsRow k A) (few : (powerImage m (rowBag A)).card < q)
    (hits : 0 < powerCount m 1 (rowBag A)) (qp : q.Prime)
    (ap : ∀ x, (A x ^ m) ^ q = 1) (ne : t ≠ 1) (some : ¬ ∀ x, A x ^ m = 1) :
    ∃ x ∈ products t A, ∃ y ∈ products t A, x ^ m ≠ 1 ∧ y ^ m ≠ 1 ∧ x ^ m ≠ y ^ m := by
  have impossible (a : ℂ) (aq : a ^ q = 1)
      (only : ∀ z ∈ products t A, z ^ m = 1 ∨ z ^ m = a) : False := by
    have all := SingleShift.one_difference hk row qp aq few only
    have dvd := period_label (full_matches hk row all.ge) 1
    rw [full_order (by rw [n]; decide) ne] at dvd
    have stop := Nat.le_of_dvd hits dvd
    rw [power_sites, ← card_univ] at stop
    exact some fun x => card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) stop) x (mem_univ _)
  by_cases one : ∀ z ∈ products t A, z ^ m = 1
  · exact (impossible 1 (one_pow q) fun z h => .inl (one z h)).elim
  push Not at one
  obtain ⟨x, hx, nx⟩ := one
  have xp : (x ^ m) ^ q = 1 := by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx
    rw [mul_pow, ← star_pow, mul_pow, ← star_pow, ap, ap, star_one, one_mul]
  refine ⟨x, hx, ?_⟩
  by_contra! no
  exact impossible _ xp fun y hy => or_iff_not_imp_left.mpr fun ny => (no y hy nx ny).symm

/-- Distinct moving labels in the full corrected list. -/
@[expose]
def Moving (m : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, x ^ m ≠ 1 ∧ y ^ m ≠ 1 ∧ x ^ m ≠ y ^ m

theorem Layer.moves (hk : 0 < k) (n : Fintype.card G = 7) (pair : (A, B) ∈ legendrePairs k G)
    (l : Row k A) (r : Row k B) (qp : q.Prime) (lo : 5 ≤ q)
    (h : Layer q m A B) (qm : q ∣ m) (fd : 5 ∣ m) (ne : t ≠ 1) :
    Moving m (rowBag (correctedList A B t)) := by
  rw [Assembly.corrected]
  rcases not_and_or.mp (h.2.2.2 qm) with left | right
  · have a := l.small h.1 fd
    obtain ⟨x, hx, y, hy, f⟩ := Septet.moves hk n pair.1 (a.1.trans_lt (by omega : 3 < q))
      a.2 qp h.2.1 ne left
    exact ⟨x, by simp [hx], y, by simp [hy], f⟩
  have b := r.small h.1 fd
  obtain ⟨x, hx, y, hy, f⟩ := Septet.moves hk n pair.2.1 (b.1.trans_lt (by omega : 3 < q))
    b.2 qp h.2.2.1 ne right
  exact ⟨x, by simp [hx], y, by simp [hy], f⟩

end ConductorDescent.Interval.Small.Septet
