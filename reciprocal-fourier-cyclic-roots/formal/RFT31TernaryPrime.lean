module

public import RFT31TernaryStatement
public import RFT31TernaryOrigin
public import RFT31AnchorClique
public import RFT31FamilyRoot

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower

variable {n : ℕ} [NeZero n] {ω : ℂ} {A B x : ZMod n → ℂ}

open GraphFamily

theorem prime_bound {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hn : n = p ^ a) :
    atLength n := by
  intro v w hv hw hm
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z n :=
    ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  have hk := frequency_mem 0 z
  have hmem := profile_mem (s := 0) hw z
  have hco := Anchor.individual hz hk (fixed_torsion hw) hmem
  have hy : profile z w 0 = ((1 : ℕ) : ℂ) := by
    rw [Nat.cast_one]
    exact zero_value_ternary hz hv hw hm
  exact from_known_opposite hz hk (fixed_torsion hv) hw hm hmem
    (Anchor.prime_power hco hp ha hn hy hp.not_dvd_one)

theorem length26 : atLength 26 := by
  intro v w hv hw hp
  exact (length_26 0 v w hv hw hp).1

/-- Membership in the nine selected small lengths between two and 41. -/
abbrev SmallPrime (n : ℕ) : Prop :=
  n = 2 ∨ n = 5 ∨ n = 8 ∨ n = 11 ∨ n = 17 ∨ n = 23 ∨ n = 29 ∨ n = 32 ∨ n = 41

theorem simple (h : SmallPrime n) : atLength n := by
  rcases h with h|h|h|h|h|h|h|h|h
  · exact prime_bound Nat.prime_two (by decide : 0 < 1) h
  · exact prime_bound (by decide : Nat.Prime 5) (by decide : 0 < 1) h
  · exact prime_bound Nat.prime_two (by decide : 0 < 3) h
  · exact prime_bound (by decide : Nat.Prime 11) (by decide : 0 < 1) h
  · exact prime_bound (by decide : Nat.Prime 17) (by decide : 0 < 1) h
  · exact prime_bound (by decide : Nat.Prime 23) (by decide : 0 < 1) h
  · exact prime_bound (by decide : Nat.Prime 29) (by decide : 0 < 1) h
  · exact prime_bound Nat.prime_two (by decide : 0 < 5) h
  · exact prime_bound (by decide : Nat.Prime 41) (by decide : 0 < 1) h

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
