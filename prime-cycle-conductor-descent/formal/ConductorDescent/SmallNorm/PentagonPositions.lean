module

public import ConductorDescent.SmallNorm.IsolatedSites
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.PowerImages

/-!
# Choosing two positions on a pentagon

A power coprime to five gives five distinct labels. Avoiding one
and an inverse pair still leaves two labels. If seven divides the exponent
and the pentagon lies among the thirty-fifth roots we may choose the entries so that
their product is a seventh root.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

variable {k m : ℕ} {b c w : ℂ}

theorem pentagon_sites (hk : 0 < k) (hb : b ∈ roots k) (cop : Nat.Coprime 5 m) (c : ℂ) :
    ∃ w ∈ cycleBag 5 b, ∃ v ∈ cycleBag 5 b, w ≠ v ∧ Avoids m c w ∧ Avoids m c v := by
  let T : Finset ℂ := {1, c ^ m, (c ^ m)⁻¹}
  let U := powerImage m (cycleBag 5 b)
  have cap : T.card ≤ 3 := (card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))
  have len : U.card = 5 := labels_exact hk hb (by decide) cop
  have many : 1 < (U \ T).card := by
    have := le_card_sdiff T U
    omega
  have get (x) (h : x ∈ U \ T) :
      ∃ w ∈ cycleBag 5 b, w ^ m = x ∧ Avoids m c w := by
    obtain ⟨mem, out⟩ := mem_sdiff.mp h
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp mem)
    refine ⟨w, hw, rfl, ?_⟩
    simpa only [T, Avoids, mem_insert, mem_singleton, not_or, ne_eq, inv_eq_iff_eq_inv] using out
  obtain ⟨x, hx, y, hy, diff⟩ := one_lt_card.mp many
  obtain ⟨w, hw, rfl, left⟩ := get x hx
  obtain ⟨v, hv, rfl, right⟩ := get y hy
  exact ⟨w, hw, v, hv, fun eq => diff (congrArg (· ^ m) eq), left, right⟩

theorem seventh_partner (hk : 0 < k) (hb : b ∈ roots k) (root : b ^ 35 = 1)
    (sd : 7 ∣ m) (hw : w ∈ cycleBag 5 b) (out : Avoids m c w) :
    ∃ v ∈ cycleBag 5 b, w ≠ v ∧ Avoids m c v ∧ w * v ∈ roots 7 := by
  have fp : Nat.Prime 5 := by decide
  have cop : Nat.Coprime 5 7 := by decide
  have val : w ^ 35 = 1 := by
    change w ^ (5 * 7) = 1
    rw [pow_mul, cycle_power fp hw, ← pow_mul, root]
  have nw := letter_ne_zero (by decide : 35 ≠ 0) val
  have target : (w ^ 7)⁻¹ ∈ powerImage 7 (cycleBag 5 b) := by
    rw [projected_member hk hb fp cop, inv_pow, ← pow_mul, ← pow_mul, val, root, inv_one]
  obtain ⟨v, hv, eq⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp target)
  have mul : (w * v) ^ 7 = 1 := by rw [mul_pow, eq, mul_inv_cancel₀ (pow_ne_zero _ nw)]
  have also : v ^ m = (w ^ m)⁻¹ := by
    obtain ⟨r, rfl⟩ := sd
    rw [pow_mul, pow_mul, eq, inv_pow]
  have lower : w ^ 7 ≠ 1 := by
    intro h
    exact out.1 (letter_of_dvd sd h)
  refine ⟨v, hv, ?_, ?_, mul⟩
  · intro same
    have sq : (w ^ 7) ^ 2 = 1 := by
      rw [← same] at mul
      simpa only [pow_two, mul_pow] using mul
    exact lower (Interval.equal_powers (by decide : Nat.Coprime 2 5) (by decide)
      (sq.trans (one_pow _).symm) (by rw [← pow_mul, val, one_pow]))
  rw [Avoids, also, inv_inv]
  exact ⟨inv_ne_one.mpr out.1, out.2.2, out.2.1⟩

end ConductorDescent.SmallNorm
