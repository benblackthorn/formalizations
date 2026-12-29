module

public import RFT31HalfSix

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

variable {p a e m q : ℕ}

open CongruenceTorus.ShortRelation

theorem options (h : blocks a m) : 3 ≤ m ∧
    ((∀ j, usable (78*a) m j) ∨
      ∃ J : Finset ℕ, 5 ≤ J.card ∧ ∀ j ∈ J, j < m ∧ usable (78*a) m j) := by
  have hd : 2 ∣ 78*a := dvd_mul_of_dvd_left (by decide) _
  rcases h with h | h | ⟨h, hh⟩ | h | ⟨hp, hm⟩
  · subst m
    exact ⟨le_rfl, Or.inl (every_power (by decide) (dvd_mul_of_dvd_left (by decide) _))⟩
  · subst m
    exact ⟨by decide, Or.inl (four_powers hd)⟩
  · subst m
    exact ⟨by decide, Or.inl (every_power (by decide) (dvd_mul_of_dvd_right hh _))⟩
  · subst m
    have hu (i j : ℕ) (hi : i < 6) (hj : j < 6) (ha : ¬usable (78*a) 10 i)
        (hb : ¬usable (78*a) 10 j) : i = j := by
      obtain ⟨hi', hi''⟩ := ten_powers hd hi ha
      obtain ⟨hj', hj''⟩ := ten_powers hd hj hb
      exact unique_bad (by decide : Nat.Prime 5) hi' hj' hi'' hj''
    obtain ⟨J, hc, hx⟩ := select_five hu
    exact ⟨by decide, Or.inr ⟨J, hc, fun j hj =>
      ⟨lt_trans (hx j hj).1 (by decide), (hx j hj).2⟩⟩⟩
  · have hu (i j : ℕ) (hi : i < 6) (hj : j < 6) (ha : ¬usable (78*a) m i)
        (hb : ¬usable (78*a) m j) : i = j :=
      unique_bad hp (by omega) (by omega) ha hb
    obtain ⟨J, hc, hx⟩ := select_five hu
    exact ⟨by omega, Or.inr ⟨J, hc, fun j hj =>
      ⟨lt_trans (hx j hj).1 (by omega), (hx j hj).2⟩⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
