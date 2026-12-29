module

public import RFW8NestedCyclotomicShift

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
  (w8NestedAnalyticSum)

/-- Exponential power series through degree ten with the given scalar. -/
@[expose] def scalarExp (b : K) : K[X] :=
  ∑ k ∈ Finset.range 11, C (invFact k*b^k)*X^k

/-- Difference of the two truncated exponentials at opposite offsets. -/
@[expose] def formalSine (h v : K) : K[X] :=
  scalarExp (v-h)-scalarExp (-(v-h))

/-- Difference of the two exponential approximations in the truncated logarithm. -/
@[expose] def logSine (h v : K) : K[X] :=
  expApprox (v-h)-expApprox (-(v-h))

/-- Signed combination of exponential determinants at opposite last columns. -/
@[expose] def formalSigned (p : Fin 5 → K) (c : Fin 4 → K) (h : K) : K[X] :=
  formalSine h (-1)*(expPolynomial p (appendKey c (-1))).det+
    formalSine h 1*(expPolynomial p (appendKey c 1)).det

/-- Signed determinant combination after substitution of the truncated logarithm. -/
@[expose] def approximateSigned (p : Fin 5 → K) (c : Fin 4 → K) (h : K) : K[X] :=
  logSine h (-1)*(approxMatrix p (appendKey c (-1))).det+
    logSine h 1*(approxMatrix p (appendKey c 1)).det

theorem scalar_exp_comp (b : K) :
    (scalarExp b).comp truncatedLog = expApprox b := by
  change (compRingHom truncatedLog) (scalarExp b) = expApprox b
  simp only [scalarExp,expApprox,map_sum,map_mul,map_pow,
    Polynomial.coe_compRingHom_apply,C_comp,X_comp]

theorem approximate_signed_comp (p : Fin 5 → K) (c : Fin 4 → K) (h : K) :
    approximateSigned p c h = (formalSigned p c h).comp truncatedLog := by
  change approximateSigned p c h = (compRingHom truncatedLog) (formalSigned p c h)
  simp only [approximateSigned,formalSigned,formalSine,logSine,map_add,map_sub,map_mul,
    Polynomial.coe_compRingHom_apply,scalar_exp_comp]
  have mapped (b : Fin 5 → K) :
      (approxMatrix p b).det = (expPolynomial p b).det.comp truncatedLog := by
    rw [approx_matrix_eq_comp,← Polynomial.coe_compRingHom_apply,
      RingHom.map_det,RingHom.mapMatrix_apply]
  rw [mapped,mapped]

private theorem mapped_sine_error (h v : K) :
    (X : K[X])^11 ∣ (shiftedSine h v).map (Int.castRingHom K)-logSine h v := by
  have a := binomial_log_mod11 (v-h).val
  have b := binomial_log_mod11 (-(v-h)).val
  have e : (shiftedSine h v).map (Int.castRingHom K)-logSine h v =
      ((1+X)^(v-h).val-expApprox (v-h)) -
        ((1+X)^(-(v-h)).val-expApprox (-(v-h))) := by
    simp [shiftedSine,logSine,Polynomial.map_sub,Polynomial.map_pow,
      Polynomial.map_add,Polynomial.map_one,Polynomial.map_X]; ring
  rw [e]
  exact dvd_sub (by simpa [ZMod.natCast_zmod_val] using a)
    (by simpa [ZMod.natCast_zmod_val] using b)

private theorem exp_approx_constant (b : K) : (expApprox b).coeff 0=1 := by
  have e := small_binomial_log_read ⟨b.val,b.val_lt⟩ (0 : Fin 11)
  change ((1+X : K[X])^b.val).coeff 0=(expApprox (b.val:K)).coeff 0 at e
  simpa [coeff_one_add_X_pow,ZMod.natCast_zmod_val] using e.symm

private theorem log_sine_grade (h v : K) : (X : K[X]) ∣ logSine h v := by
  have d : (X : K[X])^1 ∣ logSine h v := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have e : k=0 := by omega
    rw [e]
    simp [logSine,exp_approx_constant]
  simpa only [pow_one] using d

private theorem mapped_minor_grade (p c : Fin 5 → K) :
    (X : K[X])^10 ∣ (rawModMatrix p c).det := by
  obtain ⟨Q,hQ⟩ := shifted_integer_minor_grade
    (fun i => (p i).val) (fun j => (c j).val)
  rw [← map_shifted_minor,hQ,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X]
  exact dvd_mul_right _ _

/-- The known integer sine order and actual matrix error combine
to yield the retained relative degree six, at ordinary polynomial order 18. -/
private theorem sine_minor_error (u v : FiveCode) (p : Fin 5 → K)
    (c : Fin 4 → K) (h b : K) (inj : Function.Injective p)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hc : ∀ j, (appendKey c b j)^5=v.e1*(appendKey c b j)^4-
      v.e2*(appendKey c b j)^3+v.e3*(appendKey c b j)^2-
        v.e4*appendKey c b j+v.e5) :
    (X : K[X])^18 ∣
      (shiftedSine h b).map (Int.castRingHom K)*(rawModMatrix p (appendKey c b)).det-
        logSine h b*(approxMatrix p (appendKey c b)).det := by
  let R := (rawModMatrix p (appendKey c b)).det
  let A := (approxMatrix p (appendKey c b)).det
  let S := (shiftedSine h b).map (Int.castRingHom K)
  let T := logSine h b
  have e : S*R-T*A=(S-T)*R+T*(R-A) := by ring
  change (X : K[X])^18 ∣ S*R-T*A
  rw [e]
  obtain ⟨a,ha⟩ := mapped_sine_error h b
  obtain ⟨r,hr⟩ := mapped_minor_grade p (appendKey c b)
  obtain ⟨b',hb'⟩ := log_sine_grade h b
  obtain ⟨q,hq⟩ := raw_minor_mod17 u v p (appendKey c b) inj hp hc
  change S-T=X^11*a at ha
  change R=X^10*r at hr
  change T=X*b' at hb'
  change R-A=X^17*q at hq
  rw [ha,hq,hr,hb']
  apply dvd_add
  · exact ⟨X^3*a*r,by ring⟩
  · exact ⟨b'*q,by ring⟩

theorem signed_approx_div18 (u vNeg vPos : FiveCode) (p : Fin 5 → K)
    (c : Fin 4 → K) (h : K) (inj : Function.Injective p)
    (hp : ∀ i, (p i)^5=u.e1*(p i)^4-u.e2*(p i)^3+
      u.e3*(p i)^2-u.e4*p i+u.e5)
    (hNeg : ∀ j, (appendKey c (-1) j)^5=vNeg.e1*(appendKey c (-1) j)^4-
      vNeg.e2*(appendKey c (-1) j)^3+vNeg.e3*(appendKey c (-1) j)^2-
        vNeg.e4*appendKey c (-1) j+vNeg.e5)
    (hPos : ∀ j, (appendKey c 1 j)^5=vPos.e1*(appendKey c 1 j)^4-
      vPos.e2*(appendKey c 1 j)^3+vPos.e3*(appendKey c 1 j)^2-
        vPos.e4*appendKey c 1 j+vPos.e5)
    (raw : (X : K[X])^21 ∣ (shiftedSigned p c h).map (Int.castRingHom K)) :
    (X : K[X])^18 ∣ approximateSigned p c h := by
  have d18 := (pow_dvd_pow (X : K[X]) (by decide : 18≤21)).trans raw
  have err :
      (X : K[X])^18 ∣ (shiftedSigned p c h).map (Int.castRingHom K)-
        approximateSigned p c h := by
    unfold shiftedSigned approximateSigned
    simp only [Polynomial.map_add,Polynomial.map_mul,map_shifted_minor]
    have rearrange :
        (shiftedSine h (-1)).map (Int.castRingHom K)*(rawModMatrix p (appendKey c (-1))).det+
        (shiftedSine h 1).map (Int.castRingHom K)*(rawModMatrix p (appendKey c 1)).det-
        (logSine h (-1)*(approxMatrix p (appendKey c (-1))).det+
         logSine h 1*(approxMatrix p (appendKey c 1)).det) =
        ((shiftedSine h (-1)).map (Int.castRingHom K)*(rawModMatrix p (appendKey c (-1))).det-
         logSine h (-1)*(approxMatrix p (appendKey c (-1))).det)+
        ((shiftedSine h 1).map (Int.castRingHom K)*(rawModMatrix p (appendKey c 1)).det-
         logSine h 1*(approxMatrix p (appendKey c 1)).det) := by ring
    rw [rearrange]
    exact dvd_add (sine_minor_error u vNeg p c h (-1) inj hp hNeg)
      (sine_minor_error u vPos p c h 1 inj hp hPos)
  have pay := dvd_sub d18 err
  rwa [sub_sub_cancel] at pay

/-- Ordinary-polynomial composition by a zero-constant unit-linear
coordinate preserves vanishing low coefficients. Proof by least nonzero
coefficient, with no formal field quotient inversion. -/
theorem compose_linear_preserves_order (P L : K[X]) (n : ℕ)
    (h0 : L.coeff 0=0) (h1 : L.coeff 1=1)
    (hd : (X : K[X])^n ∣ P.comp L) : (X : K[X])^n ∣ P := by
  classical
  apply X_pow_dvd_iff.mpr
  by_contra hn
  obtain ⟨j,hj⟩ := not_forall.mp hn
  have bad : ∃ i, i<n ∧ P.coeff i≠0 := ⟨j,not_imp.mp hj⟩
  let k := Nat.find bad
  have hk : k<n ∧ P.coeff k≠0 := Nat.find_spec bad
  have lower : ∀ j<k, P.coeff j=0 := by
    intro j hj
    by_contra he
    have hle : k≤j := Nat.find_min' bad ⟨lt_trans hj hk.1,he⟩
    omega
  obtain ⟨Q,hQ⟩ := X_pow_dvd_iff.mpr lower
  have ld : (X : K[X])^1 ∣ L := X_pow_dvd_iff.mpr (by
    intro r hr
    have e : r=0 := by omega
    rwa [e])
  obtain ⟨R,hR⟩ := ld
  rw [pow_one] at hR
  have r0 : R.coeff 0=1 := by
    rw [hR,coeff_X_mul] at h1
    exact h1
  have readQ : ((X : K[X])^k*Q).coeff k=Q.coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul Q k 0
  have q0 : Q.coeff 0≠0 := by
    intro e
    apply hk.2
    rw [hQ,readQ,e]
  have zero := X_pow_dvd_iff.mp hd k hk.1
  have qc : (Q.comp L).coeff 0=Q.coeff 0 := by
    calc
      _ = (Q.comp L).eval 0 := coeff_zero_eq_eval_zero _
      _ = Q.eval (L.eval 0) := eval_comp
      _ = Q.coeff 0 := by rw [← coeff_zero_eq_eval_zero,h0,coeff_zero_eq_eval_zero]
  have compEq : P.comp L=X^k*(R^k*(Q.comp L)) := by
    rw [hQ,mul_comp,pow_comp,X_comp,hR,mul_pow,mul_assoc]
  have readComp : ((X : K[X])^k*(R^k*(Q.comp L))).coeff k =
      (R^k*(Q.comp L)).coeff 0 := by
    simpa only [zero_add] using coeff_X_pow_mul (R^k*(Q.comp L)) k 0
  rw [compEq,readComp,mul_coeff_zero,qc] at zero
  have rc : (R^k).coeff 0=1 := by
    change constantCoeff (R^k)=1
    rw [map_pow]
    change (R.coeff 0)^k=1
    rw [r0,one_pow]
  rw [rc,one_mul] at zero
  exact q0 zero

end RF.Central11.W8Nested
end
