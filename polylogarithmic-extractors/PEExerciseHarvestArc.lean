module

public import PEExercisePeriodic
import PEProofs

public section
noncomputable section

/-! # Direct slope and graph counts with a higher Frobenius power and a second rank allowance -/

section

namespace PolylogExtractors.Exercise.Applications
open Classical Finset

theorem arc_applied :
    ∃ n : ℕ, 64 ≤ n ∧
      let v := advicePower (2*scale n)
      let Q := 2^(2*v)
      let w := 9*(2*v)
      ∃ (L : Type) (_ : Field L) (_ : Fintype L) (θ : L),
        Fintype.card L = Q^9 ∧ Fintype.card L = 2^w ∧ slopePair v θ 0 1 ∧
        let S := {x : L // slopeMember Q θ 0 x ∧ x^8 + 1 ≠ 0 ∧ slopeMember Q θ 1 (x^8 / (x^8+1))}
        let G := {x : L // slopeMember Q θ 0 x ∧ ∃ y, slopeMember Q θ 1 y ∧
          2^(w-2) < graphIntersection (AddMonoidHom.id _) x y}
        0 < Nat.card S ∧ Nat.card S ≤ 9*Q^6 ∧
        0 < Nat.card G ∧ Nat.card G ≤ 10*Q^6 ∧ 10*Q^6 < Q^7 := by
  obtain ⟨n,hn,L,hL,fL,θ,l,l',_,p,_,_,_,_,a⟩ := separation_applied
  let v := advicePower (2*scale n)
  let Q := 2^(2*v)
  let w := 9*(2*v)
  have hv : 8*(2*scale n+1) ≤ v := Nat.le_pow_clog (by decide : 1 < 3) _
  have hw : 32*2 ≤ w := by unfold w; omega
  have b := Verified.separation n (scale n) (2*scale n) (by omega) le_rfl le_rfl L l
    θ 0 1 p 3 1 0 1 1 (by simp)
  have c := Verified.alignment n (scale n) (2*scale n) (by omega) le_rfl le_rfl
    w 2 (by decide) hw (dvd_refl w) L l' θ 0 1 p (AddMonoidHom.id _)
  have m : slopeMember Q θ 0 0 := match_zero (by unfold Q; positivity) _ _
  have m' : slopeMember Q θ 1 0 := match_zero (by unfold Q; positivity) _ _
  have s : Nonempty {x : L // slopeMember Q θ 0 x ∧ x^8 + 1 ≠ 0 ∧
      slopeMember Q θ 1 (x^8 / (x^8+1))} := ⟨0,m,by simp,by simpa using m'⟩
  have g : Nonempty {x : L // slopeMember Q θ 0 x ∧ ∃ y, slopeMember Q θ 1 y ∧
      2^(w-2) < graphIntersection (AddMonoidHom.id _) x y} := by
    refine ⟨0,m,0,m',?_⟩
    rw [axis,l']
    exact Nat.pow_lt_pow_right (by decide) (show w-2 < w by omega)
  refine ⟨n,hn,L,hL,fL,θ,l,l',p,Nat.card_pos,?_,Nat.card_pos,c,a⟩
  simpa only [show (2:ℕ)^3 = 8 by decide,one_mul,zero_mul,add_zero] using b

end PolylogExtractors.Exercise.Applications

end
