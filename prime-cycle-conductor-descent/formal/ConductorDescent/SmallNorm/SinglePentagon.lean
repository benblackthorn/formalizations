module

public import ConductorDescent.SmallNorm.SingleTen
public import ConductorDescent.Interval.LagCounts
import ConductorDescent.SmallNorm.FourOverlaps
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.PowerImages
import ConductorDescent.Interval.TriangleLists

/-!
# Agreements when the pentagon has its own coset

Suppose all internal products come from one pentagon or from
triangles. Then every base-coset product is a third or a fifth
root. A translated triangle with its three terms in that union
must contain one. Thus all nontrivial fifth roots are supplied
by the sole pentagon, if by any block. The pentagon sites would
have zero or four internal edges at every nonidentity shift.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {B : G → ℂ}
  {a : ℂ} {R : Multiset ℂ}

private theorem triangle_count (hk : 0 < k) (ha : a ∈ roots k)
    (support : ∀ z ∈ R, z ^ 15 = 1 → z ^ 3 = 1 ∨ z ^ 5 = 1) (sub : cycleBag 3 a ≤ R) :
    powerCount 5 1 (cycleBag 3 a) = (cycleBag 3 a).count 1 := by
  have p : Nat.Prime 3 := by decide
  rw [count_coprime hk ha p (by decide), Triangles.cycle_multiplicity p
    (letter_ne_zero hk.ne' ha), one_pow, ← pow_mul]
  have iff : 1 = a ^ (5 * 3) ↔ 1 = a ^ 3 := by
    constructor
    · intro eq
      by_contra diff
      have forced : powerCount 5 1 (cycleBag 3 a) = 3 := by
        rw [← card_cycleBag 3 a, powerCount]
        conv_rhs => rw [← Multiset.card_map (· ^ 5)]
        apply Multiset.count_eq_card.mpr
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
        have base : z ^ 15 = 1 := by
          rw [show 15 = 3 * 5 by rfl, pow_mul, cycle_power p hz, ← pow_mul]
          exact eq.symm
        exact ((support z (Multiset.mem_of_le sub hz) base).resolve_left
          (fun h => diff (h.symm.trans (cycle_power p hz)))).symm
      have low := powerCount_other hk.ne' (by decide : Nat.Prime 5) p (by decide) 1 ha
      omega
    intro eq
    rw [mul_comm 5 3, pow_mul, ← eq, one_pow]
  simp only [iff]

private theorem few_fifths (hk : 0 < k) (split : Three k 3 3 5 R)
    (support : ∀ z ∈ R, z ^ 15 = 1 → z ^ 3 = 1 ∨ z ^ 5 = 1) (one : R.count 1 = 1) :
    powerCount 5 1 R = 1 ∨ powerCount 5 1 R = 5 := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, eq⟩ := split
  have left := triangle_count hk ha support (by rw [eq]; exact le_self_add)
  have right := triangle_count hk hb support (by rw [eq]; exact le_trans le_self_add le_add_self)
  rw [eq, Multiset.count_add, Multiset.count_add,
    Triangles.cycle_multiplicity (by decide) (letter_ne_zero hk.ne' hc), one_pow] at one
  rw [eq, powerCount_add, powerCount_add, left, right, count_full (by decide) dvd_rfl]
  by_cases h : c ^ 5 = 1
  · rw [ite_eq_left h]
    rw [ite_eq_left h.symm] at one
    omega
  rw [ite_eq_right h]
  rw [ite_eq_right (Ne.symm h)] at one
  omega

/-- The label c occurs four or five times, with equal fifth powers.
At every other occupied label the cubes are constant. -/
structure Separate (B : G → ℂ) (c : ℂ) : Prop where
  injective : Function.Injective B
  size : powerCount 15 c (rowBag B) = 4 ∨ powerCount 15 c (rowBag B) = 5
  common : ∀ x y, B x ^ 15 = B y ^ 15 →
    (B x ^ 15 = c ∧ B x ^ 5 = B y ^ 5) ∨ (B x ^ 15 ≠ c ∧ B x ^ 3 = B y ^ 3)

theorem LoneRow.no_separate (single : LoneRow k B) (sep : Separate B a) : False := by
  classical
  let S := univ.filter fun x => B x ^ 15 = a
  have card : S.card = 4 ∨ S.card = 5 := by
    simpa only [power_sites] using sep.size
  apply no_four_overlaps single.size card
  intro t ne
  let f := fun x => B x * star (B (x * t))
  have same (x : G) (m : ℕ) : f x ^ m = 1 ↔ B x ^ m = B (x * t) ^ m := by
    rw [show f x = B x * star (B (x * t)) from rfl,
      star_eq_inv single.odd.pos.ne' (single.row _), ← div_eq_mul_inv, div_pow,
      div_eq_one_iff_eq (pow_ne_zero _ (letter_ne_zero single.odd.pos.ne' (single.row _)))]
  have diff (x : G) : f x ≠ 1 := by
    intro h
    have eq := (same x 1).mp (by rw [pow_one, h])
    rw [pow_one, pow_one] at eq
    exact ne (mul_left_cancel ((sep.injective eq).symm.trans (mul_one _).symm))
  have low (x : G) (base : f x ^ 15 = 1) :
      (B x ^ 15 = a ∧ f x ^ 5 = 1) ∨ f x ^ 3 = 1 := by
    rw [same, same]
    exact (sep.common x (x * t) ((same x 15).mp base)).imp id And.right
  have support (z : ℂ) (mem : z ∈ 1 ::ₘ products t B) (base : z ^ 15 = 1) :
      z ^ 3 = 1 ∨ z ^ 5 = 1 := by
    rcases Multiset.mem_cons.mp mem with rfl | h
    · exact .inl (one_pow _)
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp h
    exact (low x base).symm.imp id And.right
  have one : (1 ::ₘ products t B).count 1 = 1 := by
    have miss : 1 ∉ products t B := by
      intro h
      obtain ⟨x, _, eq⟩ := Multiset.mem_map.mp h
      exact diff x eq
    rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr miss]
  have edge (x : G) : f x ^ 5 = 1 ↔ B x ^ 15 = a ∧ B (x * t) ^ 15 = a := by
    constructor
    · intro h
      have base : f x ^ 15 = 1 := letter_of_dvd (by decide : 5 ∣ 15) h
      have hit := (low x base).resolve_right
        (fun e => diff x (coprime_roots (by decide : Nat.Coprime 3 5) e h))
      exact ⟨hit.1, ((same x 15).mp base).symm.trans hit.1⟩
    rintro ⟨l, r⟩
    rcases sep.common x (x * t) (l.trans r.symm) with h | h
    · exact (same x 5).mpr h.2
    exact (h.1 l).elim
  have eq : overlap S t = powerCount 5 1 (products t B) := by
    rw [overlap, products, powerCount_row, card_filter, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    change _ = if f x ^ 5 = 1 then 1 else 0
    simp [edge, S, ite_and]
  have h := few_fifths single.odd.pos (single.split ne) support one
  simp only [powerCount, Multiset.map_cons, one_pow, Multiset.count_cons_self] at h
  rw [eq, powerCount]
  omega

end ConductorDescent.SmallNorm.Time.Ten
