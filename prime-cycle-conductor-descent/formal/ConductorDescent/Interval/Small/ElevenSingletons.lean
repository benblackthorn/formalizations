module

public import ConductorDescent.Interval.Small.ElevenLag
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.Upper.OffsetPairs

/-!
# Ratios involving the singleton in a positive row
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

/-- All fifth powers in the row lie in {1, z, z⁻¹}. -/
@[expose]
def Near (z : ℂ) (X : Multiset ℂ) : Prop :=
  ∀ x ∈ X, x ^ 5 = 1 ∨ x ^ 5 = z ∨ x ^ 5 = z⁻¹

private theorem hit_cost (ko : Odd k) (ha : a ∈ roots k) (ne : z ≠ 1) :
    let u := powerCount 5 z (cycleBag 5 a) + powerCount 5 z⁻¹ (cycleBag 5 a)
    u ≤ 5 ∧ (u = 5 → a ^ 5 = z ∨ a ^ 5 = z⁻¹) := by
  have no (l : a ^ 5 = z) (r : a ^ 5 = z⁻¹) : False := by
    have hz : z ∈ roots k := l ▸ (letter_pow ha : a ^ 5 ∈ roots k)
    have nz := letter_ne_zero ko.pos.ne' hz
    have sq : z ^ 2 = 1 := by
      rw [pow_two]
      exact (congrArg (z * ·) (l.symm.trans r)).trans (mul_inv_cancel₀ nz)
    have neg := (sq_eq_one_iff.mp sq).resolve_left ne
    change z ^ k = 1 at hz
    rw [neg, ko.neg_pow, one_pow] at hz
    norm_num at hz
  simp only [count_full (by decide : Nat.Prime 5) (dvd_refl 5)]
  split_ifs <;> simp_all

private theorem cross_cost (na : a ≠ 0) (b z : ℂ) :
    25 ∣ links 5 z (cycleBag 5 a) (cycleBag 5 b) := by
  rw [links_block (full_block (by decide) na) (dvd_refl 5), card_cycleBag,
    count_full (by decide) (dvd_refl 5)]
  split <;> decide

private theorem positive_cost (ko : Odd k) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (row : X = {1} + (cycleBag 5 a + cycleBag 5 b)) (nz : z ≠ 0) (ne : z ≠ 1)
    (cap : links 5 z X X ≤ 20) :
    links 5 z X X ≤ 10 ∧ (links 5 z X X = 10 → Near z X) := by
  have d : 25 ∣ links 5 z (cycleBag 5 a + cycleBag 5 b) (cycleBag 5 a + cycleBag 5 b) := by
    rw [links_left, links_right, links_right]
    exact dvd_add (dvd_add (cross_cost (letter_ne_zero ko.pos.ne' ha) _ _)
      (cross_cost (letter_ne_zero ko.pos.ne' ha) _ _))
      (dvd_add (cross_cost (letter_ne_zero ko.pos.ne' hb) _ _)
        (cross_cost (letter_ne_zero ko.pos.ne' hb) _ _))
  have h := hit_cost ko ha ne
  have g := hit_cost ko hb ne
  rw [row, Upper.adjust_links nz ne, powerCount_add, powerCount_add] at cap ⊢
  refine ⟨by omega, fun eq x hx => ?_⟩
  rcases Multiset.mem_add.mp hx with h1 | h2
  · rw [Multiset.mem_singleton.mp h1, one_pow]
    exact .inl rfl
  rcases Multiset.mem_add.mp h2 with l | r
  · rw [cycle_power (by decide) l]
    exact .inr (h.2 (by omega))
  rw [cycle_power (by decide) r]
  exact .inr (g.2 (by omega))

theorem singleton_labels (ko : Odd k) (n : Fintype.card G = 11)
    (l : Double k 5 5 A) (r : Double k 5 5 B) (nz : z ≠ 0) (ne : z ≠ 1)
    (total : links 5 z (rowBag A) (rowBag A) + links 5 z (rowBag B) (rowBag B) = 20) :
    Near z (rowBag A) ∧ Near z (rowBag B) := by
  obtain ⟨a, ha, b, hb, x⟩ := l.plus (by omega)
  obtain ⟨c, hc, d, hd, y⟩ := r.plus (by omega)
  obtain ⟨la, fa⟩ := positive_cost ko ha hb x nz ne (by omega)
  obtain ⟨lb, fb⟩ := positive_cost ko hc hd y nz ne (by omega)
  exact ⟨fa (by omega), fb (by omega)⟩

end ConductorDescent.Interval.Small
