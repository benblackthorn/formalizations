module

public import ConductorDescent.SmallNorm.SingleTen
import ConductorDescent.SmallNorm.SingleNegative
import ConductorDescent.SmallNorm.FourLabels
import ConductorDescent.SmallNorm.SingleLabels
import ConductorDescent.SmallNorm.SingleBase
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.PowerImages
import Mathlib.GroupTheory.Sylow

/-!
# Excluding a positive row paired with an eleven-cycle

At a shift of order two the sole pentagon lies in the base
coset, by inversion. Its four nonidentity cubes require four
distinct ordered pairs of different blocks whose fifteenth powers
agree. Even three such pairs force the four blocks into at most
two cosets, a case already ruled out.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {B : G → ℂ} {a : ℂ} {t : G}

private theorem base_pentagon (single : LoneRow k B) (ne : t ≠ 1) (inv : t⁻¹ = t) :
    ∃ c ∈ roots k, c ^ 15 = 1 ∧ cycleBag 5 c ≤ 1 ::ₘ products t B := by
  obtain ⟨_, a, _, _, ⟨_, _, b, _, c, hc, rfl⟩, eq⟩ := single.split ne
  refine ⟨c, hc, ?_, by rw [eq]; exact le_trans le_add_self le_add_self⟩
  by_contra miss
  have diff : c ^ 15 ≠ (c ^ 15)⁻¹ := by
    intro e
    have two : (c ^ 15) ^ 2 = 1 := by
      rw [sq]
      exact (congrArg (· * c ^ 15) e).trans
        (inv_mul_cancel₀ (pow_ne_zero _ (letter_ne_zero single.odd.pos.ne' hc)))
    exact miss (coprime_roots single.odd.coprime_two_left two (letter_pow hc))
  have opposite := inverse_count (m := 15) single.odd.pos single.row single.row miss t
  rw [inv, away_count miss, away_count (inv_ne_one.mpr miss)] at opposite
  have equal : powerCount 15 (c ^ 15) (1 ::ₘ products t B) =
      powerCount 15 (c ^ 15)⁻¹ (1 ::ₘ products t B) := by
    simp only [powerCount, Multiset.map_cons, Multiset.count_cons, one_pow, ite_eq_right miss,
      ite_eq_right (inv_ne_one.mpr miss), add_zero]
    unfold powerCount at opposite
    omega
  rw [eq] at equal
  simp only [powerCount_add, count_full (by decide : Nat.Prime 5) (by decide : 5 ∣ 15),
    count_full (by decide : Nat.Prime 3) (by decide : 3 ∣ 15), ite_true,
    ite_eq_right diff] at equal
  split_ifs at equal <;> omega

omit [Group G] in
private theorem cube_cover (form : ∃ X, Three k 3 3 3 X ∧ rowBag B = 1 ::ₘ X) :
    ∃ u : Fin 4 → ℂ, u 0 = 1 ∧ (∃ x, B x ^ 15 = 1) ∧ ∀ x, ∃ i, B x ^ 3 = u i := by
  obtain ⟨_, ⟨_, a, _, _, ⟨_, _, b, _, c, _, rfl⟩, split⟩, eq⟩ := form
  rw [split] at eq
  refine ⟨![1, a ^ 3, b ^ 3, c ^ 3], rfl, ?_, fun x => ?_⟩
  · have one : 1 ∈ rowBag B := by rw [eq]; exact Multiset.mem_cons_self _ _
    obtain ⟨x, _, h⟩ := Multiset.mem_map.mp one
    exact ⟨x, by rw [h, one_pow]⟩
  have mem : B x ∈ rowBag B := Multiset.mem_map_of_mem B (mem_univ_val _)
  rw [eq, Multiset.mem_cons, Multiset.mem_add, Multiset.mem_add] at mem
  rcases mem with h | h | h | h
  · exact ⟨0, by rw [h, one_pow]; rfl⟩
  · exact ⟨1, cycle_power (by decide : Nat.Prime 3) h⟩
  · exact ⟨2, cycle_power (by decide : Nat.Prime 3) h⟩
  exact ⟨3, cycle_power (by decide : Nat.Prime 3) h⟩

private theorem many_contacts (single : LoneRow k B) {u : Fin 4 → ℂ}
    (cover : ∀ x, ∃ i, B x ^ 3 = u i) (ha : a ∈ roots k) (base : a ^ 15 = 1)
    (sub : cycleBag 5 a ≤ 1 ::ₘ products t B) :
    3 ≤ (contacts (fun i => u i ^ 5)).card := by
  let L := fun i => u i ^ 5
  let f := fun p : Fin 4 × Fin 4 => u p.1 / u p.2
  have all : powerImage 3 (cycleBag 5 a) ⊆ insert 1 ((contacts L).image f) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    by_cases one : x ^ 3 = 1
    · exact mem_insert.mpr (.inl one)
    have root : (x ^ 3) ^ 5 = 1 := by
      rw [← pow_mul, mul_comm 3 5, pow_mul, cycle_power (by decide : Nat.Prime 5) hx,
        ← pow_mul]
      exact base
    rcases Multiset.mem_cons.mp (Multiset.mem_of_le sub hx) with h | h
    · exact (one (by rw [h, one_pow])).elim
    obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp h
    obtain ⟨i, hi⟩ := cover y
    obtain ⟨j, hj⟩ := cover (y * t)
    have nz : u j ≠ 0 := hj ▸ pow_ne_zero _ (letter_ne_zero single.odd.pos.ne' (single.row _))
    have eq : (B y * star (B (y * t))) ^ 3 = u i / u j := by
      rw [star_eq_inv single.odd.pos.ne' (single.row _), ← div_eq_mul_inv, div_pow, hi, hj]
    rw [eq, div_pow, div_eq_one_iff_eq (pow_ne_zero _ nz)] at root
    have diff : i ≠ j := by
      intro h
      exact one (eq.trans (by rw [h, div_self nz]))
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨(i, j),
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _, mem_univ _, diff⟩, root⟩, eq.symm⟩))
  have large := (card_le_card all).trans (card_insert_le _ _)
  rw [labels_exact single.odd.pos ha (by decide) (by decide)] at large
  exact le_trans (by omega : 3 ≤ ((contacts L).image f).card) card_image_le

theorem LoneRow.impossible (single : LoneRow k B) : False := by
  obtain ⟨t, ord⟩ := exists_prime_orderOf_dvd_card (G := G) 2 (by rw [single.size]; decide)
  have inv : t⁻¹ = t := inv_eq_of_mul_eq_one_right (by rw [← sq, ← ord, pow_orderOf_eq_one])
  have ne : t ≠ 1 := by rintro rfl; simp at ord
  obtain ⟨a, ha, base, sub⟩ := base_pentagon single ne inv
  obtain ⟨u, first, hit, cover⟩ := cube_cover single.positive
  obtain ⟨b, two⟩ := contacts_cover (many_contacts single cover ha base sub)
  apply single.outside
  apply single.two_labels hit (a := b)
  intro x
  obtain ⟨i, hi⟩ := cover x
  rw [show 15 = 3 * 5 by rfl, pow_mul, hi]
  simpa only [first, one_pow] using two i

end ConductorDescent.SmallNorm.Time.Ten
