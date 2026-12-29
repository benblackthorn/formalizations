module

public import RFT31FifthRotation
import RFT31MotionTurn
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {F G : Presentation} {z a t : ℂ} {r : Bool}

theorem forceExponent {e : ℤ} (ha : a ^ 12 ≠ 1) (hl : -2 ≤ e) (hr : e ≤ 2)
    (he : (a ^ e) ^ 6 = 1) : e = 0 := by
  by_contra h0
  apply ha
  rw [flipped] at he
  have hd : ∃ j : ℤ, (2 : ℤ) = e * j := by
    have hc : e = -2 ∨ e = -1 ∨ e = 1 ∨ e = 2 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact ⟨-1,by decide⟩
    · exact ⟨-2,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨1,by decide⟩
  obtain ⟨j,hj⟩ := hd
  have h2 : (a ^ (6 : ℕ)) ^ ((2 : ℕ) : ℤ) = 1 := by
    change (a ^ (6 : ℕ)) ^ (2 : ℤ) = 1
    rw [hj, zpow_mul, he, one_zpow]
  rw [zpow_natCast, ← pow_mul] at h2
  exact h2

theorem forcedStill (hF : short F) (hG : short G) (h : rotating F G a r)
    (ha : a ^ 12 ≠ 1) : still F := by
  intro t ht
  funext b i
  obtain ⟨c,e,hc,hl,hr,eq⟩ := entry hF b i
  dsimp only at eq
  have h6 := recover hF hG h b i
  rw [eq a h.1, mul_pow, hc, one_mul] at h6
  have he := forceExponent ha hl hr h6
  rw [eq t ht, eq 1 norm_one, he, zpow_zero, zpow_zero]

theorem twistNorm (ha : ‖a‖ = 1) (r : Bool) (ht : ‖t‖ = 1) :
    ‖twist a r t‖ = 1 := by
  cases r <;> simp [twist, ha, ht]

theorem normalized (hz : IsPrimitiveRoot z 5) (hF : short F) (hG : short G)
    (h : rotating F G a r) :
    (a ^ 12 = 1 ∧ ∃ g : Frame, ∀ t : ℂ, ‖t‖ = 1 → G t = view g (F (twist a r t))) ∨
      (still F ∧ still G ∧ ∃ g : Frame, G 1 = view g (F 1)) := by
  have hu := Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by decide)
  obtain ⟨g,hg⟩ := h.2 z hu
  by_cases ha : a ^ 12 = 1
  · exact Or.inl ⟨ha,g,(readFrame hz hF hG ⟨a,ha,r⟩ g).mp hg⟩
  have hs := forcedStill hF hG h ha
  let p : Turn := ⟨1,one_pow _,false⟩
  have hg' : G z = view g (F (turn p z)) := by
    rw [hs _ (turnNorm p hu), hg, hs _ (twistNorm h.1 r hu)]
  have hall := (readFrame hz hF hG p g).mp hg'
  have hc : ∀ t : ℂ, ‖t‖ = 1 → G t = view g (F 1) := by
    intro t ht
    rw [hall t ht, hs _ (turnNorm p ht)]
  exact Or.inr ⟨hs, fun t ht => (hc t ht).trans (hc 1 norm_one).symm, g, hc 1 norm_one⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
