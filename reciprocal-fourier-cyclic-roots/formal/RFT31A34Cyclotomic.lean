module

public import RFT31A34Labels

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot

/-- Four actual evaluation conditions on a coefficient. P34 verifies
them independently for the forward and the backward coefficient. -/
structure TraceData34 (u y : ℂ) (F : ℂ → ℂ) : Prop where
  path : ∀ z w x : ℂ, Path31 z w u u → Path31 z w y x → Path31 z w (F y) (F x)
  third : F (y^3) = F y
  ninth : F (y^9) = F y
  trace : F y + F (y^2) + F (y^4) + F (y^8) = 0

theorem residue34 {x : ℂ} {m : ℕ} (h : x^m=1)
    (a b : ℕ) (r : a%m=b) : x^a=x^b := by
  rw [← r]
  calc
    x^a = x^(a%m) * (x^m)^(a/m) := by rw [← pow_mul,← pow_add,Nat.mod_add_div]
    _ = x^(a%m) := by rw [h,one_pow,mul_one]

variable {u y t : ℂ} {F G : ℂ → ℂ} {A : ℤ}

theorem send34 (p : TraceData34 u y F) (q : TraceData34 u y G)
    {N a : ℕ} (hn : 0 < N) (ha : Nat.Coprime a N)
    (un : u^N=1) (yn : y^N=1) (tn : t^N=1) (fix : u^a=u)
    (base : root31 (F y) (A : ℂ) (G y) t) :
    root31 (F (y^a)) (A : ℂ) (G (y^a)) (t^a) := by
  unfold root31 at base ⊢
  refine substitute31 hn ha ?_ base
  intro z w roots
  have f := roots u un
  rw [fix] at f
  have r := roots y yn
  have v := roots t tn
  exact (((p.path z w _ f r).mul (v.pow 2)).add
    ((Path31.int (z:=z) (w:=w) A).mul v)).add (q.path z w _ f r)

/-- The first reduction fixes y itself. Coefficients are frozen before
the choice of any allowed offset. -/
theorem reduce78_34 (p : TraceData34 u y F) (q : TraceData34 u y G)
    (hu : u^3=1) (hy : y^13=1)
    {n : ℕ} (hn : 0 < n) (ht : IsPrimitiveRoot t n)
    (hA : (A : ℂ) ≠ 0) (base : root31 (F y) (A : ℂ) (G y) t) :
    t^78=1 := by
  have hfix : fixed31 n t := by
    refine ⟨F y,(A : ℂ),G y,hA,base,?_⟩
    intro s hs unit
    have H (x : ℂ) (h : x^39=1) : x^(39*n)=1 ∧ x^(1+s)=x := by
      constructor
      · rw [pow_mul,h,one_pow]
      · obtain ⟨i,hi⟩ := hs
        rw [hi,pow_add,pow_one,pow_mul,h,one_pow,mul_one]
    obtain ⟨un,uf⟩ := H u (by
      change u^(3*13)=1
      rw [pow_mul,hu,one_pow])
    obtain ⟨yn,yf⟩ := H y (by
      change y^(13*3)=1
      rw [pow_mul,hy,one_pow])
    have tn : t^(39*n)=1 := by
      rw [Nat.mul_comm 39 n,pow_mul,ht.pow_eq_one,one_pow]
    have e := send34 p q (Nat.mul_pos (by decide : 0 < 39) hn)
      ((next_unit31 hs).mul_right unit) un yn tn uf base
    rw [yf] at e
    exact e
  exact (ht.pow_eq_one_iff_dvd 78).mpr (fixed_divides31 hn ht hfix)

/-- Powers 55 and 61 fix u and act on y by 3 and 9.
The required distinctness is on the t roots, not on y alone. -/
theorem reduce6_34 (p : TraceData34 u y F) (q : TraceData34 u y G)
    (hu : u^3=1) (hy : y^13=1) (nt : t ≠ 0)
    (tt : ∃ n : ℕ, 0<n ∧ t^n=1)
    (hA : (A : ℂ) ≠ 0) (base : root31 (F y) (A : ℂ) (G y) t) :
    t^6=1 := by
  obtain ⟨n,hn,ht⟩ := actual_order31 tt
  have tn := reduce78_34 p q hu hy hn ht hA base
  have un : u^78=1 := by change u^(3*26)=1; rw [pow_mul,hu,one_pow]
  have yn : y^78=1 := by change y^(13*6)=1; rw [pow_mul,hy,one_pow]
  have e := send34 p q (a:=55) (by decide : 0<78) (by decide) un yn tn
    ((residue34 hu 55 1 (by decide)).trans (pow_one _)) base
  have f := send34 p q (a:=61) (by decide : 0<78) (by decide) un yn tn
    ((residue34 hu 61 1 (by decide)).trans (pow_one _)) base
  rw [residue34 hy 55 3 (by decide),p.third,q.third] at e
  rw [residue34 hy 61 9 (by decide),p.ninth,q.ninth] at f
  by_contra bad
  have sep (k : ℕ) (g : Nat.gcd k 78=6) : t ≠ t^(1+k) := by
    intro eq
    have r : t^k=1 := by
      apply mul_left_cancel₀ nt
      rw [← pow_succ',mul_one,Nat.add_comm k 1]
      exact eq.symm
    have h := Nat.dvd_gcd (ht.dvd_of_pow_eq_one k r) (ht.dvd_of_pow_eq_one 78 tn)
    rw [g] at h
    exact bad ((ht.pow_eq_one_iff_dvd 6).mpr h)
  refine no_triangle31 hA base e f (sep 54 (by decide)) (sep 60 (by decide)) ?_
  intro eq
  apply bad
  apply mul_left_cancel₀ (pow_ne_zero 55 nt)
  rw [← pow_add,mul_one]
  exact eq.symm

end RFT31.OriginalSix.Pilot
