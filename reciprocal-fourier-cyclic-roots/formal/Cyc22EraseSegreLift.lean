module

public import Cyc22EraseSegreRatio
public import Mathlib.Algebra.MvPolynomial.Eval

public section

/- First factor the homogeneous ratios through every moving row.
   Then kill the actual radial torsion, still before s = 0. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {m : SegreFamily q R} {c : Choice q k h w} {v : R}

/-- Polynomial evaluation at the assigned gauge coordinates. -/
@[expose] def evaluate (m : SegreFamily q R) (c : Choice q k h w) (v : R) :
    Poly →ₐ[ℂ] R := MvPolynomial.aeval (m.letters c v)

theorem read_letter (m : SegreFamily q R) (c : Choice q k h w) (v : R) (a : Slot) :
    m.evaluate c v (varAt a) = m.letters c v a := by
  rw [evaluate,varAt,MvPolynomial.aeval_X]

theorem rows_vanish (hv : v * m.F c.L c.I = 1) (mu : c.μ = m.μ) (nu : c.ν = m.ν)
    (t : Row) : m.evaluate c v (equation c t) = 0 := by
  cases t with
  | normalize =>
    rw [equation,map_sub,read_letter,scalar,(m.evaluate c v).commutes,letters,
      mul_assoc,hv,mul_one,sub_self]
  | conormal =>
    rw [equation,map_sub,read_letter,scalar,(m.evaluate c v).commutes,letters,
      mul_assoc,hv,mul_one,sub_self]
  | time i =>
    simp only [equation,map_sub,sub_eq_zero,map_mul,map_add,map_one,scalar,
      (m.evaluate c v).commutes,read_letter]
    rw [paired_slot (c := c) hv,m.time,mu,← mul_assoc]; rfl
  | freq j =>
    have wave_eq := congrFun (fwd_map (m.evaluate c v) q (fun i => varAt (.time i))) j
    change m.evaluate c v (fwd q (fun i => varAt (.time i)) j) =
      fwd q (fun i => m.evaluate c v (varAt (.time i))) j at wave_eq
    simp only [equation,map_sub,sub_eq_zero,map_mul,map_add,map_neg,map_one,scalar,
      (m.evaluate c v).commutes,wave_eq,read_letter,nu]
    exact frequency_slot (c := c) hv j
  | annihilate i =>
    simp only [equation,map_add,dual,map_sum,map_mul,(m.evaluate c v).commutes,read_letter]
    exact annihilate_slot m c v i

theorem through_rows (E : Poly →ₐ[ℂ] R)
    (zero : ∀ t, E (equation c t) = 0) :
    ∃ B : Before c →ₐ[ℂ] R, ∀ f, B (intoBefore c f) = E f := by
  have rel : relationIdeal c ≤ RingHom.ker E.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    exact zero t
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (relationIdeal c) E (fun _ h => rel h),fun _ => rfl⟩

theorem through_closure (B : Before c →ₐ[ℂ] R) (reg : RegularAt (B (rho c))) :
    ∃ ψ : After c →ₐ[ℂ] R, ∀ x, ψ (toClosure (rho c) x) = B x := by
  have no_torsion (n : ℕ) (y : R) (e : B (rho c)^n * y = 0) : y = 0 := by
    induction n with
    | zero => simpa only [pow_zero,one_mul] using e
    | succ n ih =>
      rw [pow_succ',mul_assoc] at e
      exact ih (reg _ e)
  have kill (x : Before c) (hx : x ∈ away (rho c)) : B x = 0 := by
    obtain ⟨n,e⟩ := hx
    apply no_torsion n
    rw [← map_pow,← map_mul,e,map_zero]
  exact ⟨Ideal.Quotient.liftₐ (R₁ := ℂ) (away (rho c)) B kill,fun _ => rfl⟩

theorem moving_map (hv : v * m.F c.L c.I = 1) (reg : RegularAt m.g)
    (mu : c.μ = m.μ) (nu : c.ν = m.ν) :
    ∃ ψ : After c →ₐ[ℂ] R, ∀ i, ψ (coord c i) = m.letters c v i := by
  obtain ⟨B,read⟩ := through_rows (c := c) (m.evaluate c v) (rows_vanish hv mu nu)
  have nz : RegularAt (B (rho c)) := by
    rw [rho,read,read_letter]
    exact radial_regular (c := c) hv reg
  obtain ⟨ψ,lifted⟩ := through_closure (c := c) B nz
  refine ⟨ψ,?_⟩
  intro i
  change ψ (toClosure (rho c) (intoBefore c (varAt i))) = _
  rw [lifted,read,read_letter]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
