module

public import RFT31HalfFactor
public import RFT31ShortPrime
public import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

variable {p a e m q : ℕ}

open CongruenceTorus.ShortRelation

/-- The progression term is coprime to the combined modulus. -/
abbrev usable (e m j : ℕ) := (1+e*j).Coprime (e*m)

/-- Six candidates, deleting at most one bad residue. -/
theorem select_five
    (h : ∀ i j : ℕ, i < 6 → j < 6 → ¬usable e m i → ¬usable e m j → i = j) :
    ∃ J : Finset ℕ, 5 ≤ J.card ∧ ∀ j ∈ J, j < 6 ∧ usable e m j := by
  by_cases hc : ∀ j < 6, usable e m j
  · exact ⟨Finset.range 6, by decide,
      fun j hj => ⟨Finset.mem_range.mp hj, hc j (Finset.mem_range.mp hj)⟩⟩
  replace hc : ∃ j < 6, ¬usable e m j := by
    by_contra! he
    exact hc he
  obtain ⟨i, hi, hn⟩ := hc
  refine ⟨(Finset.range 6).erase i, ?_, ?_⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hi), Finset.card_range]
  · intro j hj
    obtain ⟨he, hr⟩ := Finset.mem_erase.mp hj
    exact ⟨Finset.mem_range.mp hr, by
      by_contra hf
      exact he (h j i (Finset.mem_range.mp hr) hi hf hn)⟩

theorem every_power (hp : p.Prime) (hd : p ∣ e) (j : ℕ) : usable e p j := by
  by_contra hn
  exact (bad_index hp hn).1 hd

theorem four_powers (hd : 2 ∣ e) (j : ℕ) : usable e 4 j := by
  have h := every_power (by decide : Nat.Prime 2) hd j
  obtain ⟨hu, hv⟩ := Nat.coprime_mul_iff_right.mp h
  change (1+e*j).Coprime (e*(2*2))
  exact Nat.coprime_mul_iff_right.mpr ⟨hu, Nat.coprime_mul_iff_right.mpr ⟨hv,hv⟩⟩

theorem ten_powers (hd : 2 ∣ e) {i : ℕ} (hi : i < 6) (hn : ¬usable e 10 i) :
    i < 5 ∧ ¬usable e 5 i := by
  have h : ¬usable e 5 i := by
    intro he
    have h2 := every_power (by decide : Nat.Prime 2) hd i
    unfold usable at hn
    rw [show e*10 = e*5*2 by omega] at hn
    exact hn (Nat.coprime_mul_iff_right.mpr ⟨he, (Nat.coprime_mul_iff_right.mp h2).2⟩)
  refine ⟨?_, h⟩
  by_contra he
  have hi' : i = 5 := by omega
  subst i
  apply h
  unfold usable
  simpa only [mul_one] using (Nat.coprime_add_mul_left_left 1 (e*5) 1).mpr
    (Nat.coprime_one_left _)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
