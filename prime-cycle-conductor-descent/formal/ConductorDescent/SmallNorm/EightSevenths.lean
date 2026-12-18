module

public import ConductorDescent.SmallNorm.MarkedRows
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Generators
import ConductorDescent.Interval.ListCycles

/-!
# Coordinates at seven and the eight-term completions

Use the step of the difference triple as the seventh-root generator.
The marks then have exponents zero, one and three or the complementary
four exponents. At order eight the length leaves at most one marked
pentagon.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {k : ℕ} {S T : Finset (Fin 7)} {X : Multiset ℂ}

/-- One multiplier and one primitive seventh root describe both lists. -/
theorem seventh_coordinates (part : SeventhPart S) :
    ∃ T : Finset (Fin 7), T.card = 3 ∧ (S = T ∨ S = Tᶜ) ∧
      ∃ a ∈ roots 7, ∃ v : ℂ, IsPrimitiveRoot v 7 ∧
        seventhBag T = {a, a * v, a * v ^ 3} ∧
        seventhBag Tᶜ = {a * v ^ 2, a * v ^ 4, a * v ^ 5, a * v ^ 6} := by
  obtain ⟨T, tr, ⟨x, d, ne, eq⟩, side⟩ := part
  have h := root_primitive 7 (by decide)
  have co : d.val.Coprime 7 := by
    have pos : d.val ≠ 0 := fun e => ne (Fin.ext e)
    exact ((by decide : Nat.Prime 7).coprime_iff_not_dvd.mpr
      (fun dv => d.isLt.not_ge (Nat.le_of_dvd (by omega) dv))).symm
  have lists : ∀ x d : Fin 7, d ≠ 0 →
      ({x, x + d, x + 3 * d} : Finset (Fin 7)).val = {x, x + d, x + 3 * d} ∧
      ({x, x + d, x + 3 * d}ᶜ : Finset (Fin 7)).val =
        {x + 2 * d, x + 4 * d, x + 5 * d, x + 6 * d} := by decide +kernel
  obtain ⟨left, right⟩ := lists x d ne
  refine ⟨T, tr.1, side, root 7 ^ x.val, letter_pow h.pow_eq_one, _, h.pow_of_coprime _ co,
    ?_, ?_⟩
  · rw [eq, seventhBag, left]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Fin.val_add, Fin.val_mul, mod_power h, pow_add, pow_mul]
    rw [pow_right_comm (root 7) d.val 3]
    rfl
  rw [eq, seventhBag, right]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Fin.val_add, Fin.val_mul, mod_power h, pow_add, pow_mul]
  rw [pow_right_comm (root 7) d.val 2, pow_right_comm (root 7) d.val 4,
    pow_right_comm (root 7) d.val 5, pow_right_comm (root 7) d.val 6]
  rfl

/-- The three possible physical inventories. -/
theorem eight_seventh_inventory (ho : Odd k) (least : 3 = k.minFac) (sd : 7 ∣ k)
    (three : T.card = 3) (side : S = T ∨ S = Tᶜ) (legal : AllLetters k X)
    (len : X.card = 8) (sum : X.sum = (seventhBag S).sum) :
    (∃ b ∈ roots k, X = seventhBag T + cycleBag 5 b) ∨
    X = punctures 3 (seventhBag Tᶜ) ∨
    ∃ z R, seventhBag T = z ::ₘ R ∧ X = puncture 5 z + punctures 3 R := by
  have jump (q : ℕ) (qp : q.Prime) (qd : q ∣ k) (_ : q ≠ 7) (ne : q ≠ 3) :
      3 + 2 ≤ q := by
    have := qp.two_le
    obtain ⟨i, hi⟩ := ho.of_dvd_nat qd
    omega
  have sizes : (S = T ∧ (seventhBag S).card = 3 ∧ (seventhBag Sᶜ).card = 4) ∨
      (S = Tᶜ ∧ (seventhBag S).card = 4 ∧ (seventhBag Sᶜ).card = 3) := by
    rcases side with rfl | rfl <;>
      simp [seventh_card, card_compl, Fintype.card_fin, three]
  have bound := Interval.below_threshold ho least (n := (seventhBag Sᶜ).card + X.card)
    (.inl ⟨rfl, by omega⟩)
  rcases marked_row ho.pos sd (by decide) least jump legal sum bound (by omega) with
    ⟨Y, tail, eq⟩ | ⟨Y, tail, eq⟩ | ⟨q, qp, _, low, z, R, marks, Y, _, eq⟩
  · rw [eq, Multiset.card_add] at len
    obtain ⟨p, b, pp, pd, hb, e⟩ := tail.one_if_short (by omega) (by omega)
    rw [e, card_cycleBag] at len
    obtain ⟨i, hi⟩ := ho.of_dvd_nat pd
    have same : S = T := (sizes.resolve_right (by rintro ⟨_, h, _⟩; omega)).1
    obtain rfl : p = 5 := by omega
    exact .inl ⟨b, hb, by rw [eq, e, same]⟩
  · rw [eq, Multiset.card_add, punctures_card (by decide)] at len
    have zero : Y.card = 0 := by
      by_contra! ne
      exact no_short_cycles tail (by omega) (by omega)
    have same := (sizes.resolve_right (by rintro ⟨_, _, h⟩; omega)).1
    exact .inr (.inl (by rw [eq, Multiset.card_eq_zero.mp zero, add_zero, same]))
  rw [eq, Multiset.card_add, Multiset.card_add, puncture_card qp,
    punctures_card (by decide)] at len
  have total := congrArg Multiset.card marks
  rw [Multiset.card_cons] at total
  obtain rfl : q = 5 := by omega
  have zero : Y = 0 := Multiset.card_eq_zero.mp (by omega)
  have same := (sizes.resolve_left (by rintro ⟨_, _, h⟩; omega)).1
  rw [same, compl_compl] at marks
  exact .inr (.inr ⟨z, R, marks, by rw [eq, zero, add_zero]⟩)

end ConductorDescent.SmallNorm
