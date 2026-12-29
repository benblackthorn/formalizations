module

public import BHT11LevelsStatement

public section

namespace BHMain.Exceptional
open BHT11Levels

private theorem odd_four {a d : ℕ} (odd : a % 2 = 1) (ha : d ∣ a) (hd : d ∣ 4) :
    d = 1 := by
  have hb : d ≤ 4 := Nat.le_of_dvd (by decide) hd
  have table : ∀ x : Fin 5, x.val ∣ 4 → x.val = 1 ∨ x.val = 2 ∨ x.val = 4 := by
    decide
  have cases' : d = 1 ∨ d = 2 ∨ d = 4 := table ⟨d, by omega⟩ hd
  obtain ⟨b, hb'⟩ := ha
  rcases cases' with e | e | e
  · exact e
  · rw [e] at hb'
    omega
  · rw [e] at hb'
    omega

private theorem coprime_gap {k a : ℕ} (odd : a % 2 = 1)
    (gap : k = 2*a+2 ∨ k = 2*a+4) : k.Coprime a := by
  refine odd_four odd (Nat.gcd_dvd_right k a) ?_
  have low : Nat.gcd k a ∣ k - 2*a := by
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_left k a
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right k a
    refine ⟨b - 2*c, ?_⟩
    rw [Nat.mul_sub, ← hb, mul_left_comm (Nat.gcd k a) 2 c, ← hc]
  refine dvd_trans low ?_
  rcases gap with h | h
  · rw [show k - 2*a = 2 by omega]
    decide
  · simpa only [show k - 2*a = 4 by omega] using (dvd_refl (4 : ℕ))

theorem interior {k : ℕ} (hk : 0 < k) (h : ¬ exceptional k) :
    ∃ u : ℕ, 1 < u ∧ u+1 < k ∧ k.Coprime u := by
  unfold exceptional at h
  by_cases odd : k % 2 = 1
  · refine ⟨2, by omega, by omega, ?_⟩
    exact odd_four odd (Nat.gcd_dvd_left k 2)
      (dvd_trans (Nat.gcd_dvd_right k 2) (by decide : 2 ∣ 4))
  by_cases r : k % 4 = 0
  · refine ⟨k/2-1, by omega, by omega, coprime_gap (by omega) (Or.inl (by omega))⟩
  · refine ⟨k/2-2, by omega, by omega, coprime_gap (by omega) (Or.inr (by omega))⟩

private theorem residues {k : ℕ} (small : exceptional k) :
    ∀ a b : ZMod k, a*b=1 → a=1 ∨ a= -1 := by
  unfold exceptional at small
  rcases small with rfl | rfl | rfl | rfl | rfl <;> decide

theorem units {k : ℕ} (small : exceptional k) (u : (ZMod k)ˣ) :
    u = 1 ∨ u = -1 := by
  rcases residues small u.val u.inv u.val_inv with e | e
  · exact Or.inl (Units.ext e)
  · exact Or.inr (Units.ext e)

theorem outside {k : ℕ} (hk : 0 < k) (h : ¬ exceptional k) :
    ∃ u : (ZMod k)ˣ, u ≠ 1 ∧ u ≠ -1 := by
  obtain ⟨a,ha,hb,cop⟩ := interior hk h
  let u := ZMod.unitOfCoprime a cop.symm
  have hu : (u : ZMod k).val = a := by
    change (a : ZMod k).val = a
    exact ZMod.val_natCast_of_lt (by omega)
  have pos : (1 : ZMod k).val = 1 := by
    simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt (a:=1) (n:=k) (by omega))
  have neg : (-1 : ZMod k).val = k-1 := by
    cases k with
    | zero => omega
    | succ k => exact ZMod.val_neg_one k
  refine ⟨u,?_,?_⟩
  · intro e
    rw [e] at hu
    change (1 : ZMod k).val = a at hu
    omega
  · intro e
    rw [e] at hu
    change (-1 : ZMod k).val = a at hu
    omega

end BHMain.Exceptional
