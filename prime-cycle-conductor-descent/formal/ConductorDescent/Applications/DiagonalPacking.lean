module

public import ConductorDescent.Applications.QuarterParts
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Halving the bound on the simultaneous power

If a label is the ratio of two labels outside its inverse class, omit
its quarter arc. A single diagonal bit takes its place. We allow the
two inputs to be inverses of labels in the set.
-/

public section

namespace ConductorDescent

open Real Quarter

private theorem triangular_collision {T : Finset ℂ} {b : ℕ}
    (ht : T.card ≤ b) (x y : ℂ) :
    ∃ j k : ℕ, k < j ∧ j ≤ 2 * 4 ^ b ∧ side x y j = side x y k ∧
      ∀ u ∈ T, quarter (u ^ j) = quarter (u ^ k) := by
  let code (j : Fin (2 * 4 ^ b + 1)) : Bool × (↥T → Fin 4) :=
    (side x y j.val, fun u => quarter ((u : ℂ) ^ j.val))
  have hn : Fintype.card (Bool × (↥T → Fin 4)) < Fintype.card (Fin (2 * 4 ^ b + 1)) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨j, k, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code hn
  have hd : side x y j.val = side x y k.val := congrArg Prod.fst he
  have hq (u : ℂ) (hu : u ∈ T) : quarter (u ^ j.val) = quarter (u ^ k.val) :=
    congrFun (congrArg Prod.snd he) ⟨u, hu⟩
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨k.val, j.val, h, Nat.le_of_lt_succ k.isLt, hd.symm, fun u hu => (hq u hu).symm⟩
  exact ⟨j.val, k.val, h, Nat.le_of_lt_succ j.isLt, hd, hq⟩

theorem oriented_equal {u v : ℂ} (he : orientedLabel u = orientedLabel v) :
    u = v ∨ u = v⁻¹ := by
  rcases oriented_choice u with hu | hu <;> rcases oriented_choice v with hv | hv
  · exact Or.inl (hu.symm.trans (he.trans hv))
  · exact Or.inr (hu.symm.trans (he.trans hv))
  · exact Or.inr (inv_eq_iff_eq_inv.mp (hu.symm.trans (he.trans hv)))
  exact Or.inl (inv_injective (hu.symm.trans (he.trans hv)))

theorem oriented_ne {u : ℂ} (hu : u ≠ 1) : orientedLabel u ≠ 1 := by
  intro h
  rcases oriented_choice u with he | he
  · exact hu (he.symm.trans h)
  exact hu (inv_eq_one.mp (he.symm.trans h))

/-- A single relation saves a binary digit in the simultaneous bound. -/
theorem diagonal_angles {S : Finset ℂ} {b : ℕ}
    (hc : ((S.image orientedLabel).erase 1).card ≤ b + 1)
    {x y z : ℂ} (hx : orientedLabel x ∈ S.image orientedLabel)
    (hy : orientedLabel y ∈ S.image orientedLabel) (hz : z ∈ S)
    (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (hn : z ≠ 1)
    (hxz : orientedLabel x ≠ orientedLabel z) (hyz : orientedLabel y ≠ orientedLabel z)
    (he : x / y = z) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 * 4 ^ b ∧ ∃ h : ℂ → ℝ, ShortAngles S d h := by
  let T := ((S.image orientedLabel).erase 1).erase (orientedLabel z)
  have hm := oriented_ne hn
  have ht : T.card ≤ b := by
    rw [show T = _ from rfl, Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨hm, Finset.mem_image_of_mem _ hz⟩)]
    omega
  obtain ⟨j, k, hk, hj, hs, hq⟩ := triangular_collision ht x y
  have hd {u : ℂ} (hu : orientedLabel u ∈ S.image orientedLabel)
      (nu : ‖u‖ = 1) (hz' : orientedLabel u ≠ orientedLabel z) :
      turn (drift u j k) = u ^ (j - k) := by
    apply drift_turn nu hk
    by_cases h : orientedLabel u = 1
    · rw [h, one_pow, one_pow]
    exact hq _ (Finset.mem_erase.mpr ⟨hz', Finset.mem_erase.mpr ⟨h, hu⟩⟩)
  let a := drift x j k - drift y j k
  have ha : |a| < π / 2 := diagonal hs
  have hp : turn a = z ^ (j - k) := by
    rw [show a = _ from rfl, turn_sub, hd hx nx hxz, hd hy ny hyz, ← div_pow, he]
  let h (u : ℂ) := if orientedLabel u = orientedLabel z then
      (if u = z then a else -a) else drift u j k
  refine ⟨j - k, by omega, by omega, h, ?_, ?_⟩
  · simp [h, oriented_one, Ne.symm hm, drift, part]
  intro u hu
  unfold h
  split
  · next heq =>
      split
      · next e => exact ⟨ha, fun _ => by rw [e, hp]⟩
      next e =>
        have hi := (oriented_equal heq).resolve_left e
        refine ⟨by rwa [abs_neg], fun _ => ?_⟩
        rw [← zero_sub, turn_sub, turn_zero, hp, hi, inv_pow, one_div]
  next heq =>
    exact ⟨drift_small _ _ _, fun hnu => hd (Finset.mem_image_of_mem _ hu) hnu heq⟩

end ConductorDescent
