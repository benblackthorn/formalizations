module

public import ConductorDescent.SmallNorm.MomentSupport

/-!
# Removing the eleventh period from the isolated sites

Translation by an eleventh root leaves the seventy-seventh power
unchanged. Only the pentagon can still contribute at the chosen
powers. Avoid two possible thirty-fifth powers of the translation
and both orientations disappear.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {G : Type u} [CommGroup G] [Fintype G] {B : G → ℂ}
  {b c d u w : ℂ} {D : Multiset ℂ}

private theorem shifted (nb : b ≠ 0) (legal : AllLetters 7 D)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag 11 c))
    (hw : w ∈ cycleBag 5 b) (away : Avoids 77 c w) (hd : d ∈ roots 7)
    (hu : u ∈ roots 11) (miss : u ^ 35 ∉ ({1, b ^ 35 * b ^ 35} : Finset ℂ)) :
    moment B D (d / w * u) = 1 := by
  let z := d / w * u
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  have nw := pentagon_nonzero nb hw
  have nz : z ≠ 0 :=
    mul_ne_zero (div_ne_zero nd nw) (letter_ne_zero (by decide : 11 ≠ 0) hu)
  have a : z ^ 77 = (w ^ 77)⁻¹ := by
    rw [show z = d / w * u from rfl, mul_pow, div_pow,
      show d ^ 77 = 1 from letter_of_dvd (by decide) hd,
      show u ^ 77 = 1 from letter_of_dvd (by decide) hu, mul_one, one_div]
  have power (x : ℂ) (hx : x ∈ cycleBag 5 b) : x ^ 35 = b ^ 35 := by
    change x ^ (5 * 7) = b ^ (5 * 7)
    rw [pow_mul, pow_mul, cycle_power (by decide) hx]
  have h : z ^ 35 = u ^ 35 / b ^ 35 := by
    rw [show z = d / w * u from rfl, mul_pow, div_pow,
      show d ^ 35 = 1 from letter_of_dvd (by decide) hd, power w hw, one_div, inv_mul_eq_div]
  have letters (m) (dv : 7 ∣ m) : AllLetters m D := fun x hx => letter_of_dvd dv (legal x hx)
  have site (i : G) (e : B i ^ 77 = w ^ 77 ∨ B i ^ 77 = (w ^ 77)⁻¹) :
      B i ^ 35 = b ^ 35 := by
    apply power
    apply separate_label (letters 77 (by decide)) (by decide) (by decide) eq
    · rcases e with e | e <;> rw [e]
      · exact away.1
      exact inv_ne_one.mpr away.1
    rcases e with e | e <;> rw [e]
    · exact away.2.1
    exact away.2.2
  have miss1 (i : G) : z * B i ∉ D := by
    intro hit
    have get := target_label (letters 77 (by decide)) nz _ hit
    rw [a, inv_inv] at get
    have prod : (z * B i) ^ 35 = 1 := letters 35 (by decide) _ hit
    rw [mul_pow, site i (.inl get), h, div_mul_cancel₀ _ (pow_ne_zero _ nb)] at prod
    exact miss (mem_insert.mpr (.inl prod))
  have miss2 (i : G) : z⁻¹ * B i ∉ D := by
    intro hit
    have get := target_label (letters 77 (by decide)) (inv_ne_zero nz) _ hit
    rw [inv_pow, inv_inv, a] at get
    have prod := target_label (letters 35 (by decide)) (inv_ne_zero nz) _ hit
    rw [inv_pow, inv_inv, site i (.inr get), h] at prod
    exact miss (mem_insert.mpr (.inr (mem_singleton.mpr
      ((div_eq_iff (pow_ne_zero _ nb)).mp prod.symm))))
  change targets B D z / targets B D z⁻¹ = 1
  simp only [targets, Multiset.count_eq_zero.mpr (miss1 _),
    Multiset.count_eq_zero.mpr (miss2 _), pow_zero, prod_const_one, div_one]

theorem eleven_pentagon (nb : b ≠ 0) (legal : AllLetters 7 D)
    (eq : rowBag B = D + (cycleBag 5 b + cycleBag 11 c))
    (h : moment B D ∈ periodGroup G (fun i => i = 5 ∨ i = 7 ∨ i = 11)) :
    PentagonLaw 77 b c (moment B D) := by
  let T : Finset ℂ := {1, b ^ 35 * b ^ 35}
  have few : T.card < 11 := (card_insert_le _ _).trans_lt (by rw [card_singleton]; decide)
  obtain ⟨u, hu, miss⟩ := missing_translate (by decide : Nat.Prime 11)
    (by decide : Nat.Coprime 11 35) one_ne_zero few
  rw [one_mul] at miss
  intro w hw left v hv right d hd e he
  have nw := pentagon_nonzero nb hw
  have down := difference_mem h (pentagon_quotient hw hv nb) (Q := fun i => i = 7 ∨ i = 11)
    fun _ good ne => good.resolve_left ne
  have next := difference_mem down (seventh_quotient he hd) (Q := (· = 11))
    fun _ good ne => good.resolve_left ne
  have empty (x) (hx : x ∈ roots 7) :
      difference (w / v) (moment B D) (x / w * u) = 1 := by
    rw [difference_apply, mul_right_comm _ u, div_mul_div_cancel₀ nw,
      shifted nb legal eq hw left hx hu miss, shifted nb legal eq hv right hx hu miss, div_one]
  have test := single_period next (fun _ ok => ok) (d / w) hu
  rw [difference_apply, difference_apply (e / d), mul_right_comm _ u, shift_seven hd,
    empty d hd, empty e he, div_one] at test
  exact div_eq_one.mp test

end ConductorDescent.SmallNorm
