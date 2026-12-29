module

public import Cyc22EraseSegreFreeCarry

public section

/- Weighted pencil: no normalization by the section until its unit is proved. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a : ℂ} {m : SegreFamily q R}

/-- On the quotient by the unwanted hyperplane, the first
    summand in the pivot identity disappears before clearing. -/
theorem free_power (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (ok : Allowed q a) (g : m.g = 1)
    (mu : (finalPlane q a).μ = m.μ) (nu : (finalPlane q a).ν = m.ν)
    (dead : reference m.F (finalPlane q a).coeff = 0) (z : Index) :
    ∃ n : ℕ, ∃ y : R, Level m.s (entries m) (n+1) y ∧
      entries m z ^ (n+1) = m.s * y := by
  let X := entries m z
  rcases canonicalOpen X with @⟨T,ringT,algT,ρ,loc⟩
  let : CommRing T := ringT
  let : Algebra ℂ T := algT
  obtain ⟨v,hv⟩ := loc.unit
  obtain ⟨φ,read⟩ := free_pivot (ρ := ρ) (z := z) g mu nu hv
  obtain ⟨A,B,eqn⟩ := every_pivot hq rad k₀ ok z
  have kill := free_lambda (m := m) (z := z) (ρ := ρ) (v := v) (φ := φ)
    read (finalPlane q a).coeff dead
  have hs : φ ((coordinate z).moving q).s = ρ m.s := read .param
  have eq : 1 = ρ m.s * φ B := by
    have e := congrArg φ eqn
    rwa [map_one,map_add,map_mul,map_mul,kill,mul_zero,zero_add,hs] at e
  obtain ⟨n,y,hy,ey⟩ := free_carry (z := z) m ρ φ
    (free_letters (ρ := ρ) (z := z) (φ := φ) hq g hv read) B
  have zero : ρ (X^n - m.s*y) = 0 := by
    rw [map_sub,map_pow,map_mul,ey,sub_eq_zero,mul_left_comm (ρ m.s),← eq,mul_one]
  obtain ⟨j,hj⟩ := loc.clear _ zero
  have power : X^(j+n) = m.s*(X^j*y) := by
    rw [mul_sub,sub_eq_zero] at hj
    rw [pow_add,hj,mul_left_comm]
  refine ⟨j+n,(X^j*y)*X,
    ((Level.power m.s (entries m) z j).mul hy).mul (Level.slot _ _ z),?_⟩
  change X^(j+n+1) = m.s * (X^j*y*X)
  rw [pow_succ,power,mul_assoc]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread
end
