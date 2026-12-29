module

public import RFT31A34Cyclotomic

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- After reduction to order dividing six the four substitutions fix
both u and t. No analogous claim is made on a general torsion t. -/
theorem four_zero34 {u y t : ℂ} {F G : ℂ → ℂ} {A : ℤ}
    (p : TraceData34 u y F) (q : TraceData34 u y G)
    (hu : u^3=1) (hy : y^13=1) (nt : t ≠ 0)
    (tt : ∃ n : ℕ, 0<n ∧ t^n=1)
    (hA : (A : ℂ) ≠ 0) (base : root31 (F y) (A : ℂ) (G y) t) :
    False := by
  have ht := reduce6_34 p q hu hy nt tt hA base
  have h6 : u^6=1 := by change u^(3*2)=1; rw [pow_mul,hu,one_pow]
  have un : u^78=1 := by change u^(6*13)=1; rw [pow_mul,h6,one_pow]
  have yn : y^78=1 := by change y^(13*6)=1; rw [pow_mul,hy,one_pow]
  have tn : t^78=1 := by change t^(6*13)=1; rw [pow_mul,ht,one_pow]
  have atRow (a j : ℕ) (ha : Nat.Coprime a 78) (h : a%6=1) (r : a%13=j) :
      root31 (F (y^j)) (A : ℂ) (G (y^j)) t := by
    have e := send34 p q (by decide : 0<78) ha un yn tn
      ((residue34 h6 a 1 h).trans (pow_one _)) base
    rw [residue34 hy a j r,residue34 ht a 1 h,pow_one] at e
    exact e
  have x := atRow 67 2 (by decide) (by decide) (by decide)
  have b := atRow 43 4 (by decide) (by decide) (by decide)
  have c := atRow 73 8 (by decide) (by decide) (by decide)
  unfold root31 at base x b c
  apply mul_ne_zero hA nt
  linear_combination (base+x+b+c - t^2*p.trace - q.trace)/4

end RFT31.OriginalSix.Pilot
