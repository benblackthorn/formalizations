module

public import RFT31TurnInvert

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q d : ℕ} {R : Type*} [CommRing R] [IsDomain R]

theorem inverse_iterate {u : R} (hp : 0 < p) (hn : p ∣ n) (hu : u^p = 1)
    (he : p ∣ d+1) : u^d = u^(n-1) := by
  have hne : u ≠ 0 := by
    intro hz
    rw [hz,zero_pow hp.ne'] at hu
    exact zero_ne_one hu
  apply mul_right_cancel₀ hne
  rw [← pow_succ,← pow_succ,Nat.sub_add_cancel (NeZero.pos n)]
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hn
  rw [ha,hb,pow_mul,pow_mul,hu,one_pow,one_pow]

theorem frob_letter {y : R} (he : 3 ∣ d+1) (hy : y^3 = 1) :
    y^d = y^2 :=
  inverse_iterate (n := 3) (by decide : 0 < 3) (dvd_refl _) hy he

theorem power_zero [CharP R q] (hp : 0 < p) (hn : p ∣ n)
    (hq : q.Prime) (he : p ∣ q^d + 1) (hc : 3 ∣ q^d+1)
    {z : R} (hz : z^p = 1) {y : ZMod n → R} (hy : ∀ j, y j ^ 3 = 1)
    (hw : wave z y * wave (z^(n-1)) (fun j => y j ^ 2) = 0) :
    wave z y = 0 := by
  let : Fact q.Prime := ⟨hq⟩
  let f := iterateFrobenius R q d
  have h1 : f z = z ^ (n-1) := inverse_iterate hp hn hz he
  have h2 : (fun j => f (y j)) = (fun j => y j ^ 2) :=
    funext fun j => frob_letter hc (hy j)
  rcases mul_eq_zero.mp hw with h|h
  · exact h
  · apply prime_power_inj hq d
    change f (wave z y) = f 0
    rw [wave_map,h1,h2,h,map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
