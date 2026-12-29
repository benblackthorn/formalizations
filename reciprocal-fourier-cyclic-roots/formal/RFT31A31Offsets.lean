module

public import RFT31A31Factor

public section

namespace RFT31.OriginalSix.Pilot

theorem next_unit31 {m n : ℕ} (h : n ∣ m) : Nat.Coprime (1+m) n :=
  Nat.Coprime.of_dvd_right h (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left m))

private theorem gap_div31 {p s i j : ℕ}
    (hi : p ∣ 1+s*i) (hj : p ∣ 1+s*j) : p ∣ j-i := by
  obtain ⟨a,ha⟩ := hi
  obtain ⟨b,hb⟩ := hj
  refine ⟨j*a-i*b, ?_⟩
  rw [Nat.mul_sub, show p*(j*a) = j*(p*a) by ring,
    show p*(i*b) = i*(p*b) by ring, ← ha, ← hb,
    show j*(1+s*i) = j+s*i*j by ring,
    show i*(1+s*j) = i+s*i*j by ring]
  omega

/-- For p=3 both offsets work. For p>3 at most one of the three
displayed offsets is bad; no trial over primes or conductors. -/
theorem two_offsets31 {p s : ℕ} (hp : p.Prime) (h : 3 ≤ p) (hs : p=3 → p ∣ s) :
    ∃ i j : ℕ, 0 < i ∧ i < j ∧ j < p ∧
      Nat.Coprime (1+s*i) p ∧ Nat.Coprime (1+s*j) p := by
  by_cases h3 : p=3
  · have good (i : ℕ) : Nat.Coprime (1+s*i) p :=
      next_unit31 (dvd_trans (hs h3) (show s ∣ s*i from ⟨i,rfl⟩))
    exact ⟨1,2,by decide,by decide,by omega,good 1,good 2⟩
  have h12 (a : p ∣ 1+s*1) (b : p ∣ 1+s*2) : False :=
    hp.not_dvd_one (gap_div31 a b)
  have h23 (a : p ∣ 1+s*2) (b : p ∣ 1+s*3) : False :=
    hp.not_dvd_one (gap_div31 a b)
  have h13 (a : p ∣ 1+s*1) (b : p ∣ 1+s*3) : False := by
    have := Nat.le_of_dvd (by decide : 0 < 3-1) (gap_div31 a b)
    omega
  have good {a : ℕ} (ha : ¬p ∣ a) : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.mpr ha).symm
  by_cases a : p ∣ 1+s*1
  · exact ⟨2,3,by decide,by decide,by omega,good (h12 a),good (h13 a)⟩
  by_cases b : p ∣ 1+s*2
  · exact ⟨1,3,by decide,by decide,by omega,good a,good (h23 b)⟩
  exact ⟨1,2,by decide,by decide,by omega,good a,good b⟩

end RFT31.OriginalSix.Pilot
