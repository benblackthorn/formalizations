module

public import RFT41C14JOneCharge

public section

/- The signed square with one common column, after that column is translated to frequency zero.
The two shared equations impose opposite coefficients within each row dyad. This module decides
the resulting cross equality; the original-mask adapter is intentionally separate. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Fourteen.Newton

export RF.T41.Fourteen.Newton.JOne (join)

theorem distinct {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) {i j : I} (ne : i ≠ j) :
    wave ψ i ≠ wave ψ j := by
  intro h
  exact ne (ZMod.val_injective 7 (hp.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h))

/-- Difference of two waves at a common frequency. -/
@[expose] def dyad := @RF.T41.Fourteen.Newton.JOne.short

theorem dyad_ne {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) {a b u : I}
    (ab : a ≠ b) (hu : u ≠ 0) : dyad ψ a b u ≠ 0 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact sub_ne_zero.mpr (distinct hp (fun e => ab (mul_right_cancel₀ hu e)))

private def cross {R : Type} [CommRing R] (f : I → R) (a b c d u v : I) : R :=
  (f (a*u+c*v) - f (a*u+d*v) - f (b*u+c*v) + f (b*u+d*v)) -
  (f (a*v+c*u) - f (a*v+d*u) - f (b*v+c*u) + f (b*v+d*u))

private def word (a b c d u v j : I) : ℤ :=
  cross (fun i => if j=i then 1 else 0) a b c d u v

private theorem eval_word {R : Type} [CommRing R] (f : I → R) (a b c d u v : I) :
    (∑ j : I, (word a b c d u v j : R) * f j) = cross f a b c d u v := by
  have atom (i : I) :
      (∑ j : I, ((if j=i then (1:ℤ) else 0 : ℤ) : R) * f j) = f i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne
      simp [ne]
    · simp
  simp only [word,cross,Int.cast_add,Int.cast_sub,add_mul,sub_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,atom]

private theorem moment {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) {a b c d u v : I}
    (e : dyad ψ a b u * dyad ψ c d v = dyad ψ a b v * dyad ψ c d u)
    (k : ℕ) : cross (fun i : I => i^k) a b c d u v = 0 := by
  have mass : (∑ j : I, word a b c d u v j) = 0 := by
    simpa [cross] using eval_word (fun _ => (1:ℤ)) a b c d u v
  have null : spec ψ (word a b c d u v) 1 = 0 := by
    simp only [spec,mul_one]
    rw [eval_word]
    unfold dyad JOne.short at e
    simp only [cross,join hp]
    linear_combination e
  have all := spec_one_aug_zero ψ hp _ null mass
  rw [← eval_word]
  simp [all]

private theorem flip {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7) (a b u : I) :
    dyad ψ a b (-u) = -wave ψ (-((a+b)*u)) * dyad ψ a b u := by
  unfold dyad JOne.short
  rw [show a*(-u) = -((a+b)*u) + b*u by ring,
      show b*(-u) = -((a+b)*u) + a*u by ring,join hp,join hp]
  ring

/-- No root-finding. The third moment forces equality of dyad centers.
The fourth then forces opposite offsets unless the two dyads coincide.
The reverse implication is an identity over C, not a moment-only claim. -/
theorem dyad_cross_iff {ψ : ℂ} (hp : IsPrimitiveRoot ψ 7)
    {a b c d u v : I} (ab : a ≠ b) (cd : c ≠ d)
    (hu : u ≠ 0) (hv : v ≠ 0) (uv : u ≠ v) :
    dyad ψ a b u * dyad ψ c d v = dyad ψ a b v * dyad ψ c d u ↔
    a+b = c+d ∧ (a=c ∨ a=d ∨ u+v=0) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · intro e
    have nz : (a-b)*(c-d)*u*v*(u-v) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd)) hu) hv)
        (sub_ne_zero.mpr uv)
    have h3 :
        (3*((a-b)*(c-d)*u*v*(u-v))) * (a+b-(c+d)) = 0 := by
      calc
        _ = cross (fun i : I => i^3) a b c d u v := by unfold cross; ring
        _ = _ := moment hp e 3
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left
      (mul_ne_zero (by decide : (3:I) ≠ 0) nz))
    refine ⟨hs,?_⟩
    have h4 :
        (4*((a-b)*(c-d)*u*v*(u-v))) * ((u+v)*((a-c)*(a-d))) = 0 := by
      calc
        _ = (4*((a-b)*(c-d)*u*v*(u-v))) *
              ((u+v)*((a-c)*(a-d) + (a+b-(c+d))*(b+c+d))) := by
                rw [hs,sub_self,zero_mul,add_zero]
        _ = cross (fun i : I => i^4) a b c d u v := by unfold cross; ring
        _ = _ := moment hp e 4
    have hh := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by decide : (4:I) ≠ 0) nz)
    rw [mul_eq_zero,mul_eq_zero,sub_eq_zero,sub_eq_zero] at hh
    tauto
  · rintro ⟨hs,h|h|h⟩
    · subst c
      have k := add_left_cancel hs
      subst d
      ring
    · subst d
      rw [add_comm c] at hs
      have k := add_left_cancel hs
      subst c
      unfold dyad JOne.short
      ring
    · have k : v = -u := by
        calc
          v = u+v-u := by ring
          _ = -u := by rw [h,zero_sub]
      subst v
      rw [flip hp c d u,flip hp a b u,hs]
      ring

end RF.T41.Fourteen.Rows.Four
