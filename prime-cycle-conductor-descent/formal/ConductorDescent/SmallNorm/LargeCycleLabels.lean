module

public import ConductorDescent.SmallNorm.Labels
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.PowerImages

/-!
# A large prime cycle in the presence of two short label lists

Suppose one row has at most three labels modulo the thirty-fifth
roots, and the other consists of seventh roots and one large q-cycle.
For q ≥ 11 a nonbase q-cycle would need too many labels. At most seven
come from the first row and the base, with at most two more, one
for each direction across the large block.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q m : ℕ} {C : Multiset ℂ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
  {S : Finset (Fin 7)} {b : ℂ}

theorem seventh_distinct (S : Finset (Fin 7)) (cop : Nat.Coprime 7 q) :
    ((seventhBag S).map (· ^ q)).Nodup := by
  rw [seventhBag, Multiset.map_map]
  apply (Multiset.nodup_map_iff_inj_on S.nodup).mpr
  intro i _ j _ e
  have hr := root_primitive 7 (by decide)
  exact Fin.ext (hr.pow_inj i.isLt j.isLt
    (Interval.equal_powers cop (by decide) ((letter_pow (j := i.val) hr.pow_eq_one).trans
      (letter_pow (j := j.val) hr.pow_eq_one).symm) e))

omit [Group G] in
private theorem singleton_power (qp : q.Prime) (nd : (C.map (· ^ q)).Nodup)
    (eq : rowBag B = C + cycleBag q b) (x y : G)
    (outside : B x ^ q ≠ b ^ q) (same : B x ^ q = B y ^ q) : x = y := by
  have few : powerCount q (B x ^ q) (rowBag B) ≤ 1 := by
    rw [eq, powerCount_add, count_full qp (dvd_refl _), ite_eq_right outside.symm, add_zero]
    exact Multiset.nodup_iff_count_le_one.mp nd _
  rw [power_sites] at few
  exact card_le_one.mp few x (mem_filter.mpr ⟨mem_univ _, rfl⟩)
    y (mem_filter.mpr ⟨mem_univ _, same.symm⟩)

/-- Outside the large block assume the q-powers are distinct and
the m-powers agree. In a nonbase q-cycle each crossing direction
contributes at most one additional m-power. -/
theorem extra_labels_at (hk : 0 < k) (row : IsRow k B) (hb : b ∈ roots k)
    (qp : q.Prime) (nd : (C.map (· ^ q)).Nodup)
    (common : ∀ x ∈ C, ∀ y ∈ C, x ^ m = y ^ m) (eq : rowBag B = C + cycleBag q b)
    (t : G) {w : ℂ} (nz : w ≠ 1) :
    ∃ E : Finset ℂ, E.card ≤ 2 ∧ ∀ x : G, (B x * star (B (x * t))) ^ q = w →
      (B x * star (B (x * t))) ^ m = 1 ∨ (B x * star (B (x * t))) ^ m ∈ E := by
  classical
  let f := fun x => B x * star (B (x * t))
  let L := univ.filter fun x => f x ^ q = w ∧ B x ^ q = b ^ q
  let R := univ.filter fun x => f x ^ q = w ∧ B (x * t) ^ q = b ^ q
  have unit := pow_ne_zero q (letter_ne_zero hk.ne' hb)
  have ratio (x) (hit : f x ^ q = w) : B x ^ q / B (x * t) ^ q = w := by
    unfold f at hit
    rwa [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow] at hit
  have left (x) (h : x ∈ L) :
      b ^ q / B (x * t) ^ q = w ∧ B (x * t) ^ q ≠ b ^ q := by
    obtain ⟨hit, e⟩ := (mem_filter.mp h).2
    have r := ratio x hit
    rw [e] at r
    exact ⟨r, fun h => nz (by rw [← r, h, div_self unit])⟩
  have right (x) (h : x ∈ R) : B x ^ q / b ^ q = w ∧ B x ^ q ≠ b ^ q := by
    obtain ⟨hit, e⟩ := (mem_filter.mp h).2
    have r := ratio x hit
    rw [e] at r
    exact ⟨r, fun h => nz (by rw [← r, h, div_self unit])⟩
  have smallL : L.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    apply mul_right_cancel (b := t)
    apply singleton_power qp nd eq _ _ (left x hx).2
    have same := (left x hx).1.trans (left y hy).1.symm
    rw [div_eq_mul_inv, div_eq_mul_inv] at same
    exact inv_injective (mul_left_cancel₀ unit same)
  have smallR : R.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    apply singleton_power qp nd eq _ _ (right x hx).2
    exact (div_left_inj₀ unit).mp ((right x hx).1.trans (right y hy).1.symm)
  refine ⟨(L ∪ R).image (fun x => f x ^ m),
    card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add smallL smallR)), ?_⟩
  intro x hit
  have base (y) (out : B y ^ q ≠ b ^ q) : B y ∈ C := by
    have mem : B y ∈ rowBag B := Multiset.mem_map_of_mem _ (mem_univ_val _)
    rw [eq] at mem
    exact (Multiset.mem_add.mp mem).resolve_right fun h => out (cycle_power qp h)
  by_cases l : B x ^ q = b ^ q
  · exact .inr (mem_image.mpr ⟨x, mem_union.mpr
      (.inl (mem_filter.mpr ⟨mem_univ _, hit, l⟩)), rfl⟩)
  by_cases r : B (x * t) ^ q = b ^ q
  · exact .inr (mem_image.mpr ⟨x, mem_union.mpr
      (.inr (mem_filter.mpr ⟨mem_univ _, hit, r⟩)), rfl⟩)
  left
  rw [star_eq_inv hk.ne' (row _), ← div_eq_mul_inv, div_pow,
    common _ (base _ l) _ (base _ r), div_self (pow_ne_zero _ (letter_ne_zero hk.ne' (row _)))]

/-- A q-cycle above the nine-label bound has trivial projected value. -/
theorem large_cycle_base (hk : 0 < k) (hA : IsRow k A) (hB : IsRow k B)
    (left : (powerImage 35 (rowBag A)).card ≤ 3) (hb : b ∈ roots k)
    (qp : q.Prime) (high : 11 ≤ q) (eq : rowBag B = seventhBag S + cycleBag q b)
    (t : G) {a : ℂ} (ha : a ∈ roots k) (le : cycleBag q a ≤ rowBag (correctedList A B t)) :
    a ^ q = 1 := by
  by_contra nz
  have nd := seventh_distinct S ((Nat.coprime_primes (by decide) qp).mpr (by omega))
  have base := seventh_letters (by decide : 7 ∣ 35) S
  obtain ⟨E, cap, right⟩ := extra_labels_at hk hB hb qp nd
    (m := 35) (fun x hx y hy => (base x hx).trans (base y hy).symm) eq t nz
  let T := insert 1 (ratios (powerImage 35 (rowBag A)) ∪ E)
  have small : T.card ≤ 9 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_union_le _ _).trans (Nat.add_le_add (ratios_bound left) cap)))
  have sub : powerImage 35 (cycleBag q a) ⊆ T := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    have pow := cycle_power qp hw
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le le hw)
    simp only [T, mem_insert, mem_union]
    rcases i with (_ | x) | (_ | x)
    · exact .inl (one_pow _)
    · exact (ratio_hit hk hA x (x * t) _).imp id Or.inl
    · exact .inl (one_pow _)
    exact (right x pow).imp id Or.inr
  have cop : q.Coprime 35 :=
    ((Nat.coprime_primes qp (by decide : Nat.Prime 5)).mpr (by omega)).mul_right
      ((Nat.coprime_primes qp (by decide : Nat.Prime 7)).mpr (by omega))
  have := (labels_exact hk ha qp cop).symm.trans_le (card_le_card sub)
  omega

end ConductorDescent.SmallNorm
