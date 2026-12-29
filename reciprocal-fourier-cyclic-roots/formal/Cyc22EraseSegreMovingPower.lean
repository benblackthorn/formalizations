module

public import Cyc22EraseSegreMovingLetters

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {q a : ℂ}

/-- In the moving ring, each ordered entry loses one degree modulo s.
    Clear both denominators before using the principal-open kernel,
    which may introduce a further power of the same entry. -/
theorem moving_drop (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) (z : Index) :
    let d := finalPlane q a
    let m := d.moving q
    ∃ (N : ℕ) (C D : Track d q), Level m.s (entries m) N C ∧
      Level m.s (entries m) (N+1) D ∧ entries m z ^ (N+1) = C + m.s * D := by
  let d := finalPlane q a
  let m := d.moving q
  let X := entries m z
  rcases canonicalOpen X with @⟨T,ringT,algT,ρ,loc⟩
  let : CommRing T := ringT
  let : Algebra ℂ T := algT
  obtain ⟨v,hv⟩ := loc.unit
  have rr : RegularAt (ρ m.g) := principal_regular loc ((d.family q).saturated_regular)
  obtain ⟨φ,read⟩ := regular_pivot (m := m) (ρ := ρ) (z := z) rr rfl rfl hv
  obtain ⟨A,B,eqn⟩ := every_pivot hq rad k₀ ok z
  have ref : φ (reference ((coordinate z).moving q).F d.coeff) = v := by
    rw [read_lambda (m := m) (ρ := ρ) (v := v) (z := z) read d.coeff]
    change v * ρ (reference (d.moving q).F d.coeff) = v
    rw [moving_section,map_one,mul_one]
  have hs : φ ((coordinate z).moving q).s = ρ m.s := read .param
  have eq : 1 = φ A * v + ρ m.s * φ B := by
    have e := congrArg φ eqn
    rw [map_one,map_add,map_mul,map_mul,hs] at e
    change 1 = φ A * φ (reference ((coordinate z).moving q).F d.coeff) + ρ m.s * φ B at e
    rwa [ref] at e
  have carry := free_carry (z := z) m ρ φ
    (carry_letters (m := m) (ρ := ρ) (z := z) (φ := φ) hq
      (radial_letter (m := m) hq rfl) hv read)
  obtain ⟨n,y,hy,ey⟩ := carry A
  obtain ⟨k,w,hw,ew⟩ := carry B
  let C := y * X^k
  let D := w * X^(n+1)
  have low : Level m.s (entries m) (n+k) C := hy.mul (Level.power _ _ z k)
  have high : Level m.s (entries m) (n+k+1) D := by
    rw [Nat.add_comm n k,Nat.add_assoc]
    exact hw.mul (Level.power _ _ z (n+1))
  have open_eq : ρ X ^ (n+k+1) = ρ (C + m.s * D) := by
    change ρ y = ρ X ^ n * φ A at ey
    change ρ w = ρ X ^ k * φ B at ew
    calc
      _ = ρ X ^ n * ρ X ^ k * ρ X * (φ A * v + ρ m.s * φ B) := by
        rw [← eq,mul_one,pow_succ,pow_add]
      _ = (ρ X ^ n * φ A * ρ X ^ k) * (v * ρ X) +
          ρ m.s * (ρ X ^ k * φ B * (ρ X ^ n * ρ X)) := by ring
      _ = _ := by
        rw [hv,mul_one,← ey,← ew,← pow_succ]
        simp only [C,D,map_add,map_mul,map_pow]
  have zero : ρ (X^(n+k+1) - (C + m.s * D)) = 0 := by
    rw [map_sub,map_pow,open_eq,sub_self]
  obtain ⟨j,hj⟩ := loc.clear _ zero
  have power : X^(j+(n+k)+1) = X^j * C + m.s * (X^j * D) := by
    rw [mul_sub,sub_eq_zero] at hj
    rw [Nat.add_assoc j (n+k) 1,pow_add,hj,mul_add,mul_left_comm (X^j) m.s]
  refine ⟨j+(n+k),X^j*C,X^j*D,(Level.power _ _ z j).mul low,?_,power⟩
  rw [Nat.add_assoc j (n+k) 1]
  exact (Level.power _ _ z j).mul high

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
