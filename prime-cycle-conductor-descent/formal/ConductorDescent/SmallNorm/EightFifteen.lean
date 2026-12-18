module

public import ConductorDescent.SmallNorm.EightArrays
public import ConductorDescent.SmallNorm.ShortCompletion
import ConductorDescent.SmallNorm.SixFifths
import ConductorDescent.SmallNorm.EvenTwelve
import ConductorDescent.Interval.LagCounts

/-!
# Fifteenth-root marks at order eight

The marks have three distinct cube labels. A decomposition into
triangles therefore forces three fixed triangles and leaves one
free. In the other partition three marks belong to the base
pentagon and the fourth fixes the heptagon.
-/

public section

namespace ConductorDescent.SmallNorm.Eight

open Boundary ConductorDescent.Interval

variable {k : ℕ} {u w ξ : ℂ} {X : Multiset ℂ}

private theorem four_triangles (hk : 0 < k) (hu : IsPrimitiveRoot u 5)
    (legal : AllLetters k (X + fifteenBag u w)) (size : X.card = 8)
    (bal : Triangles.Balanced (X + fifteenBag u w)) :
    ∃ b ∈ roots k, X + fifteenBag u w = cycleBag 3 1 +
      (cycleBag 3 u + (cycleBag 3 u⁻¹ + cycleBag 3 b)) := by
  let Y := X + fifteenBag u w
  have one : (1 : ℂ) ∈ Y := by simp [Y, fifteenBag]
  have pos : u ∈ Y := by simp [Y, fifteenBag]
  have neg : u⁻¹ ∈ Y := by simp [Y, fifteenBag]
  have nu := hu.ne_zero (by decide)
  obtain ⟨Y₁, h₁, e₁, keep⟩ := remove_triangle bal one_ne_zero one
  have diff := (hu.pow_of_coprime 3 (by decide)).ne_one (by decide)
  obtain ⟨Y₂, h₂, e₂, keep'⟩ := remove_triangle h₁ nu (keep _ pos (by simpa using diff))
  have ne : (u⁻¹) ^ 3 ≠ u ^ 3 := by
    intro eq
    have x : (u ^ 3) ^ 2 = 1 := by
      rw [inv_pow] at eq
      exact (pow_two _).trans ((congrArg (u ^ 3 * ·) eq.symm).trans
        (mul_inv_cancel₀ (pow_ne_zero _ nu)))
    exact (by decide : ¬ 5 ∣ 2) ((hu.pow_of_coprime 3 (by decide)).dvd_of_pow_eq_one _ x)
  obtain ⟨Y₃, h₃, e₃, _⟩ := remove_triangle h₂ (inv_ne_zero nu)
    (keep' _ (keep _ neg (by simpa [inv_pow] using diff)) ne)
  have form : X + fifteenBag u w =
      cycleBag 3 1 + (cycleBag 3 u + (cycleBag 3 u⁻¹ + Y₃)) := by rw [e₁, e₂, e₃]
  have sub : Y₃ ≤ X + fifteenBag u w := by
    rw [form]
    exact le_add_self.trans (le_add_self.trans le_add_self)
  have len := congrArg Multiset.card form
  simp only [Multiset.card_add, card_cycleBag, size,
    show (fifteenBag u w).card = 4 by simp [fifteenBag]] at len
  obtain ⟨b, hb, eq⟩ := last_triangle hk (fun z hz => legal z (Multiset.mem_of_le sub hz))
    h₃ (by omega)
  exact ⟨b, hb, by rw [form, eq]⟩

private theorem five_seven (hk : 0 < k) (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (blocks : Two k 5 7 (X + fifteenBag u w)) :
    X + fifteenBag u w = cycleBag 5 1 + cycleBag 7 (w ^ 2) := by
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := blocks
  have low : 3 ≤ powerCount 5 1 (X + fifteenBag u w) := by
    rw [powerCount_add]
    have many : powerCount 5 1 (fifteenBag u w) = 3 := by
      simp [powerCount, marked_fifths hu hw, Ne.symm (hw.ne_one (by decide))]
    omega
  have fifth := (by decide : Nat.Prime 5)
  have seventh := (by decide : Nat.Prime 7)
  rw [eq, powerCount_add] at low
  have small := powerCount_other hk.ne' fifth seventh (by decide) 1 hb
  have base : a ^ 5 = 1 := by
    by_contra ne
    rw [powerCount, Multiset.count_eq_zero.mpr] at low
    · omega
    intro hit
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.mp hit
    exact ne ((cycle_power fifth hz).symm.trans e)
  have hit : w ^ 2 ∈ cycleBag 7 b := by
    have mem : w ^ 2 ∈ X + fifteenBag u w := by simp [fifteenBag]
    rw [eq] at mem
    apply (Multiset.mem_add.mp mem).resolve_left
    intro h
    have wrong := (cycle_power fifth h).trans base
    rw [← pow_mul, show 2 * 5 = 3 * 3 + 1 by decide, pow_succ, pow_mul,
      hw.pow_eq_one, one_pow, one_mul] at wrong
    exact hw.ne_one (by decide) wrong
  rw [eq, cycle_by_power fifth (letter_ne_zero hk.ne' ha) one_ne_zero
    (base.trans (one_pow _).symm), cycle_by_power seventh (letter_ne_zero hk.ne' hb)
    (pow_ne_zero _ (hw.ne_zero (by decide))) (cycle_power seventh hit).symm]

theorem fifteen_inventory (ho : Odd k) (least : 3 = k.minFac) (dv : 15 ∣ k)
    (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) (legal : AllLetters k X)
    (size : X.card = 8) (zero : X.sum + (fifteenBag u w).sum = 0) :
    (∃ b ∈ roots k, X + fifteenBag u w = cycleBag 3 1 +
      (cycleBag 3 u + (cycleBag 3 u⁻¹ + cycleBag 3 b))) ∨
    X + fifteenBag u w = cycleBag 5 1 + cycleBag 7 (w ^ 2) := by
  have letters : AllLetters k (X + fifteenBag u w) :=
    fun z hz => (Multiset.mem_add.mp hz).elim (legal z) (fifteen_letters dv hu hw z)
  have len : (X + fifteenBag u w).card = 12 := by simp [size, fifteenBag]
  have cyc := short_zero_cycles ho least _ letters (by omega) (by rwa [Multiset.sum_add])
  exact (twelve_at_three ho least cyc len).imp (four_triangles ho.pos hu letters size)
    (five_seven ho.pos hu hw)

end ConductorDescent.SmallNorm.Eight
