module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

variable {p a e m q : ℕ}

/-- Allowed orders three, four, ten, primes from seven, or five with the divisibility condition. -/
abbrev blocks (a m : ℕ) : Prop := m = 3 ∨ m = 4 ∨ (m = 5 ∧ 5 ∣ a) ∨
  m = 10 ∨ (m.Prime ∧ 7 ≤ m)

theorem shape (hp : p.Prime) : p = 2 ∨ p = 5 ∨ p = 3 ∨ 7 ≤ p := by
  by_cases h : 7 ≤ p
  · exact Or.inr (Or.inr (Or.inr h))
  have hs : ∀ x : Fin 7, x.val.Prime → x.val = 2 ∨ x.val = 5 ∨ x.val = 3 := by decide
  have hh := hs ⟨p, by omega⟩ hp
  change p = 2 ∨ p = 5 ∨ p = 3 at hh
  omega

theorem blocking_factor (h2 : ¬q ∣ 2) (h5 : ¬q ∣ 5) :
    ∃ a m, q = a*m ∧ blocks a m := by
  have hn : q ≠ 1 := fun h => h2 (by rw [h]; exact one_dvd _)
  obtain ⟨p, hp, a, ha⟩ := Nat.exists_prime_and_dvd hn
  by_cases hs : p = 2 ∨ p = 5
  · have hn' : a ≠ 1 := by
      intro h
      rw [h, mul_one] at ha
      rcases hs with he | he
      · exact h2 (by rw [ha, he])
      · exact h5 (by rw [ha, he])
    obtain ⟨l, hl, b, hb⟩ := Nat.exists_prime_and_dvd hn'
    rcases shape hl with h | h | h | h
    · rw [hb, h] at ha
      rcases hs with he | he
      · rw [he] at ha
        exact ⟨b, 4, by rw [ha]; ring, Or.inr (Or.inl rfl)⟩
      · rw [he] at ha
        exact ⟨b, 10, by rw [ha]; ring, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · rw [hb, h] at ha
      rcases hs with he | he
      · rw [he] at ha
        exact ⟨b, 10, by rw [ha]; ring, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · rw [he] at ha
        exact ⟨5*b, 5, by rw [ha]; ring,
          Or.inr (Or.inr (Or.inl ⟨rfl, dvd_mul_right _ _⟩))⟩
    · exact ⟨p*b, l, by rw [ha, hb]; ring, Or.inl h⟩
    · exact ⟨p*b, l, by rw [ha, hb]; ring, Or.inr (Or.inr (Or.inr (Or.inr ⟨hl,h⟩)))⟩
  · refine ⟨a, p, ha.trans (Nat.mul_comm p a), ?_⟩
    rcases shape hp with h | h | h | h
    · exact (hs (Or.inl h)).elim
    · exact (hs (Or.inr h)).elim
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp,h⟩)))

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
