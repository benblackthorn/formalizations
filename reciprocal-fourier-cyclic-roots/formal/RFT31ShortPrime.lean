module

public import RFT31ShortStatement
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Field.ZMod

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation

open scoped Classical

variable {ι : Type} {s : Finset ι} {a : ι → ℤ} {z : ι → ℂ} {N M p e : ℕ}

theorem smaller_factor (hn : 0 < N) (hs : captures s M) (h : ¬N ∣ M) :
    ∃ p e : ℕ, p.Prime ∧ N = e * p ∧ 0 < e ∧ e < N ∧ (p ∣ e ∨ s.card < p) := by
  have hg : Nat.gcd N M ≠ N := by
    intro he
    have hx := Nat.gcd_dvd_right N M
    rw [he] at hx
    exact h hx
  obtain ⟨q, hq, hd, he⟩ :=
    Nat.exists_prime_and_dvd_and_dvd_div (Nat.gcd_dvd_left N M) hg
  refine ⟨q, N / q, hq, (Nat.div_mul_cancel hd).symm,
    Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos, Nat.div_lt_self hn hq.one_lt, ?_⟩
  by_cases hl : s.card < q
  · exact Or.inr hl
  exact Or.inl (dvd_trans (Nat.dvd_gcd hd (hs q hq (le_of_not_gt hl))) he)

theorem bad_index (hp : p.Prime) {j : ℕ} (h : ¬(1 + e * j).Coprime (e * p)) :
    ¬p ∣ e ∧ (1 : ZMod p) + (e : ZMod p) * j = 0 := by
  have hd : p ∣ 1 + e * j := by
    by_contra he
    apply h
    apply Nat.coprime_mul_iff_right.mpr
    exact ⟨(Nat.coprime_add_mul_left_left 1 e j).mpr (Nat.coprime_one_left _),
      (hp.coprime_iff_not_dvd.mpr he).symm⟩
  have hz := (CharP.cast_eq_zero_iff (ZMod p) p (1 + e * j)).mpr hd
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hz
  refine ⟨?_, hz⟩
  intro he
  have hne := (CharP.cast_eq_zero_iff (ZMod p) p e).mpr he
  let : Fact p.Prime := ⟨hp⟩
  rw [hne, zero_mul, add_zero] at hz
  exact one_ne_zero hz

theorem unique_bad (hp : p.Prime) {i j : ℕ} (hi : i < p) (hj : j < p)
    (ha : ¬(1 + e * i).Coprime (e * p)) (hb : ¬(1 + e * j).Coprime (e * p)) :
    i = j := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h, hx⟩ := bad_index hp ha
  have hn : (e : ZMod p) ≠ 0 := mt (CharP.cast_eq_zero_iff (ZMod p) p e).mp h
  have he : (i : ZMod p) = (j : ZMod p) :=
    mul_left_cancel₀ hn (add_left_cancel (hx.trans (bad_index hp hb).2.symm))
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hv

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.ShortRelation
