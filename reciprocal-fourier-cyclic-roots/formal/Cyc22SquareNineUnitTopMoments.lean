module

public import Cyc22SquareNineUnitTopPolynomial

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators Classical

namespace Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

private theorem unit_sum_factor (σ : Signs) (a b c d e y : Z) (de : d ≠ e)
    (low : stop σ d e 0 = 0 ∧ stop σ d e 1 = 0 ∧ stop σ d e 2 = 0) :
    formSum σ (unitSix a b c d e y) = unitCoeff 5 a b c d e y * stop σ d e 3 := by
  obtain ⟨u,v,s,eq⟩ := unit_factor a b c d e y de
  calc
    _ = u*formSum σ (weightAt d e 0) + v*formSum σ (weightAt d e 1) +
        s*formSum σ (weightAt d e 2) +
        unitCoeff 5 a b c d e y*formSum σ (weightAt d e 3) := by
      simp only [formSum,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      rw [eq t]
      simp only [weightAt,pow_zero,one_mul,pow_one]
      ring
    _ = _ := by simp only [signed_weight,low.1,low.2.1,low.2.2,mul_zero,zero_add]

private theorem triple_gate {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {w : Frame.MapKey} {σ : Signs} {H : Finset Z} {d e y a b c : Z}
    (s : ColumnSpan q w σ H d e (ray q w y))
    (de : d ≠ e) (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (low : stop σ d e 0 = 0 ∧ stop σ d e 1 = 0 ∧ stop σ d e 2 = 0)
    (nz : stop σ d e 3 ≠ 0) : tripleQ a b c y = 0 := by
  have f := degree_six_vanish hq w σ a b c d e y
    (s.triple (.point ha) (.point hb) (.point hc))
  rw [unit_sum_factor σ a b c d e y de low] at f
  have z := (mul_eq_zero.mp f).resolve_right nz
  rw [unit_coeff_five] at z
  exact (mul_eq_zero.mp z).resolve_left
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by decide : (6 : Z) ≠ 0) (sub_ne_zero.mpr de)) (sub_ne_zero.mpr ab.symm))
      (sub_ne_zero.mpr ac.symm)) (sub_ne_zero.mpr bc.symm))

private def e1four (a b c f : Z) : Z := a+b+c+f
private def e2four (a b c f : Z) : Z := a*b+a*c+a*f+b*c+b*f+c*f
private def e3four (a b c f : Z) : Z := a*b*c+a*b*f+a*c*f+b*c*f

private def h2four (a b c f : Z) : Z := e1four a b c f ^ 2 - e2four a b c f
private def h3four (a b c f : Z) : Z :=
  e1four a b c f ^ 3 - 2*e1four a b c f*e2four a b c f + e3four a b c f

private def omitU (a b c f y : Z) : Z :=
  10*y^3-10*e1four a b c f*y^2+5*h2four a b c f*y-h3four a b c f

private def omitV (a b c f y : Z) : Z :=
  10*y^2-5*e1four a b c f*y+h2four a b c f

private theorem omit_last (a b c f y : Z) :
    tripleQ a b c y = omitU a b c f y + f*omitV a b c f y := by
  unfold tripleQ omitU omitV h2four h3four e1four e2four e3four
  ring

private theorem omit_third (a b c f y : Z) :
    tripleQ a b f y = omitU a b c f y + c*omitV a b c f y := by
  unfold tripleQ omitU omitV h2four h3four e1four e2four e3four
  ring

private theorem two_omissions (a b c f y : Z) (cf : c ≠ f)
    (h : tripleQ a b c y = 0) (k : tripleQ a b f y = 0) :
    omitU a b c f y = 0 ∧ omitV a b c f y = 0 := by
  have h' := omit_last a b c f y
  have k' := omit_third a b c f y
  rw [h] at h'
  rw [k] at k'
  have z : (f-c)*omitV a b c f y=0 := by
    calc
      _ = (omitU a b c f y + f*omitV a b c f y) -
          (omitU a b c f y + c*omitV a b c f y) := by ring
      _ = 0 := by rw [←h',←k',sub_self]
  have v := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr cf.symm)
  exact ⟨by simpa only [v,mul_zero,add_zero] using h'.symm,v⟩

/-- The fourth weighted moment is forced by two different omitted rows
and the two actual normalized minority keys. -/
theorem fourth_moment {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {w : Frame.MapKey} {σ : Signs} {H : Finset Z} {d e : Z} (de : d ≠ e) (len : H.card = 4)
    (s0 : ColumnSpan q w σ H d e (ray q w 0))
    (s1 : ColumnSpan q w σ H d e (ray q w 1)) :
    stop σ d e 3 = 0 := by
  have low := lower_moments hq de len s0 s1
  by_contra nz
  obtain ⟨a,b,c,f,ab,ac,af,bc,bf,cf,rfl⟩ := Finset.card_eq_four.mp len
  have ha : a ∈ ({a,b,c,f}:Finset Z) := by simp
  have hb : b ∈ ({a,b,c,f}:Finset Z) := by simp
  have hc : c ∈ ({a,b,c,f}:Finset Z) := by simp
  have hf : f ∈ ({a,b,c,f}:Finset Z) := by simp
  have g0 := two_omissions a b c f 0 cf
    (triple_gate hq s0 de ha hb hc ab ac bc low nz)
    (triple_gate hq s0 de ha hb hf ab af bf low nz)
  have g1 := two_omissions a b c f 1 cf
    (triple_gate hq s1 de ha hb hc ab ac bc low nz)
    (triple_gate hq s1 de ha hb hf ab af bf low nz)
  have h2 : h2four a b c f=0 := by simpa [omitV] using g0.2
  have h3 : h3four a b c f=0 := by simpa [omitU] using g0.1
  have lin : 10-5*e1four a b c f=0 := by
    simpa only [omitV,one_pow,mul_one,h2,add_zero] using g1.2
  have mean : e1four a b c f=2 := by
    apply mul_left_cancel₀ (show (5 : Z) ≠ 0 from by decide)
    exact (sub_eq_zero.mp lin).symm.trans (by decide)
  have bad : (10:Z)-10*2=0 := by
    simpa only [omitU,one_pow,mul_one,mean,h2,h3,mul_zero,add_zero,sub_zero] using g1.1
  exact (by decide : (10:Z)-10*2 ≠ 0) bad

end Cyc22.Rect.Grading.Regular.Singleton.Decade.Residue
