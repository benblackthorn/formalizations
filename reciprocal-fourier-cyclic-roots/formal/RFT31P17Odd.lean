module

public import RFT31P17Folding

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R]

theorem cast_parity (h₂ : (2 : R) = 0) (n : ℕ) :
    (n : R) = 0 ∨ (n : R) = 1 := by
  induction n with
  | zero => exact Or.inl Nat.cast_zero
  | succ n ih =>
    rw [Nat.cast_succ]
    rcases ih with h | h
    · exact Or.inr (by rw [h, zero_add])
    · exact Or.inl (by rw [h, one_add_one_eq_two, h₂])

theorem odd_sum [Nontrivial R] (h₂ : (2 : R) = 0) (W : Time → R)
    {a : R} (ha : a ≠ 0) (hw : ∀ k, W k = 1 ∨ W k = a)
    (S : Finset Time) (hs : S.card = 13) : (∑ k ∈ S, W k) ≠ 0 := by
  classical
  let T := S.filter (fun k => W k = 1)
  have point (k : Time) : W k = a + if W k = 1 then 1 - a else 0 := by
    by_cases h : W k = 1
    · rw [ite_eq_left h, h]; ring
    · rw [ite_eq_right h, add_zero]
      exact (hw k).resolve_left h
  have ht : (∑ k ∈ S, W k) = a + (T.card : R) * (1 - a) := by
    calc
      _ = ∑ k ∈ S, (a + if W k = 1 then 1 - a else 0) :=
        Finset.sum_congr rfl fun k _ => point k
      _ = (∑ _k ∈ S, a) + ∑ _k ∈ T, (1 - a) := by
        rw [Finset.sum_add_distrib, show T = S.filter (fun k => W k = 1) from rfl,
          Finset.sum_filter]
      _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hs,
          Nat.cast_ofNat, odd_cast h₂, one_mul]
  rw [ht]
  rcases cast_parity h₂ T.card with h | h
  · rw [h, zero_mul, add_zero]; exact ha
  · rw [h, one_mul, show a + (1 - a) = 1 by ring]; exact one_ne_zero

theorem surviving [Nontrivial R] (h₂ : (2 : R) = 0)
    {u v : R} (hu : u * v = 1) {d : ℕ}
    (horder : (u ^ d) ^ 13 = 1)
    (hgeom : (∑ i ∈ Finset.range 13, (u ^ d) ^ i) = 0) : 1 + u + v ≠ 0 := by
  intro he
  have hc : u ^ 3 = 1 := by
    calc
      _ = 1 + (u - 1) * (u * (1 + u + v)) + (u - 1) * (1 - u * v) := by ring
      _ = 1 := by rw [he, hu]; ring
  have hd : (u ^ d) ^ 3 = 1 := by rw [pow_right_comm, hc, one_pow]
  have ha : u ^ d = 1 := by
    calc
      _ = ((u ^ d) ^ 3) ^ 4 * u ^ d := by rw [hd, one_pow, one_mul]
      _ = (u ^ d) ^ 13 := by rw [← pow_mul, ← pow_succ]
      _ = 1 := horder
  have hval : (∑ i ∈ Finset.range 13, (u ^ d) ^ i) = 1 := by
    simp only [ha, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    simpa only [Nat.cast_ofNat] using odd_cast h₂
  exact one_ne_zero (hval.symm.trans hgeom)

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
