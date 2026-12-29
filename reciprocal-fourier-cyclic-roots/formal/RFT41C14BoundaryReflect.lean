module

public import RFT41C14BoundaryTrio

public section

/- Negating every exponent leaves a second determinant identity.
   Together they force equality in one labelled row or column. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem test_nz (hq : IsPrimitiveRoot q 14) (Z : Layer) (m : K)
    (size : Z.card = 3) (u : K) : test q Z m u ≠ 0 := by
  have split : test q Z m u =
      ψ q (-(u*m)) * (∑ t, (stripe Z t:ℂ)*ψ q (u*t)) := by
    rw [test,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [mul_sub,sub_eq_add_neg,ψ_add hq]
    ring
  rw [split]
  exact mul_ne_zero (ψ_ne hq _) (stripe_nz hq Z (by omega) (by omega) _)

private theorem six_sum (hq : IsPrimitiveRoot q 14) (w : K) (ne : w ≠ 0) :
    (ψ q w + (ψ q (2*w) + ψ q (4*w))) +
    (ψ q (-w) + (ψ q (-(2*w)) + ψ q (-(4*w)))) = -1 := by
  have e := wave_sum hq w
  rw [ite_eq_right ne,sum_seven,mul_zero,ψ_zero,mul_one,
    mul_comm w 2,mul_comm w 3,mul_comm w 4,mul_comm w 5,mul_comm w 6] at e
  have one : -w = 6*w := by rw [show (6:K) = -1 by decide,neg_one_mul]
  have two : -(2*w) = 5*w := by rw [show (5:K) = -2 by decide,neg_mul]
  have four : -(4*w) = 3*w := by rw [show (3:K) = -4 by decide,neg_mul]
  rw [one,two,four]
  calc
    _ = (1 + (ψ q w + (ψ q (2*w) + (ψ q (3*w) +
        (ψ q (4*w) + (ψ q (5*w) + ψ q (6*w))))))) - 1 := by ring
    _ = -1 := by rw [e,zero_sub]

theorem reflect (hq : IsPrimitiveRoot q 14) (Z : Layer) (m : K) (size : Z.card = 3)
    (c : (∑ t ∈ Z,(t-m)) = 0) (w : (∑ t ∈ Z,(t-m)^2) = 0) (u : K) :
    test q Z m (-u) = 2 - test q Z m u := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases z : u = 0
  · have a : test q Z m 0 = 1 := by
      rw [test,stripe_sum]
      norm_num [ψ_zero,ZMod.card,size]
    rw [z,neg_zero,a]
    norm_num
  obtain ⟨δ,nδ,p⟩ := centered_triple Z m size c w
  have at_zero (v : K) (nv : v ≠ 0) :
      test q Z m v = -2 * (ψ q (v*δ) + (ψ q (2*(v*δ)) + ψ q (4*(v*δ)))) := by
    let e : Equiv.Perm K :=
      { toFun := fun t => t-m, invFun := fun t => t+m
        left_inv := fun t => sub_add_cancel t m
        right_inv := fun t => add_sub_cancel_right t m }
    have zz : (∑ t, ψ q (v*(t-m))) = 0 := by
      have y := wave_sum hq v
      rw [ite_eq_right nv] at y
      rw [← y]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    have p' := p (fun t => ψ q (v*t))
    rw [test,stripe_sum,zz,p',show v*(2*δ) = 2*(v*δ) by ring,
      show v*(4*δ) = 4*(v*δ) by ring]
    ring
  have sum := six_sum hq (u*δ) (mul_ne_zero z nδ)
  rw [at_zero _ (neg_ne_zero.mpr z),at_zero _ z,neg_mul u δ,mul_neg (2:K) (u*δ),mul_neg (4:K) (u*δ)]
  calc
    _ = -2 * ((ψ q (u*δ) + (ψ q (2*(u*δ)) + ψ q (4*(u*δ)))) +
        (ψ q (-(u*δ)) + (ψ q (-(2*(u*δ))) + ψ q (-(4*(u*δ)))))) +
        2 * (ψ q (u*δ) + (ψ q (2*(u*δ)) + ψ q (4*(u*δ)))) := by ring
    _ = _ := by rw [sum]; ring

private def determinantAux (a b c d : ℂ) :=
  (a*d-b*c) - ((2-a)*(2-d)-(2-b)*(2-c))

theorem adjacent {a b c d : ℂ} (det : a*d-b*c=0)
    (mir : (2-a)*(2-d)-(2-b)*(2-c)=0) : a = b ∨ a = c := by
  have p : 2*((a-b)*(a-c)) = 0 := by
    calc
      _ = a*(determinantAux a b c d) - 2*(a*d-b*c) := by unfold determinantAux; ring
      _ = 0 := by rw [determinantAux,det,mir]; ring
  have t := mul_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (by norm_num))
  exact t.imp sub_eq_zero.mp sub_eq_zero.mp

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
