module

public import Cyc22ZeroRepeatSkewNonzeroP

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve (phase)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (skewCChart skewNChart)
open scoped BigOperators

/-- Majority exponents zero, one, two, four, five and six. -/
@[expose] def majorityPowers : Finset ℕ := {0,1,2,4,5,6}

/-- The original cubic-free signed sum, with the six actual allowed powers. -/
noncomputable def physicalU (q : C22ProjectiveRoot) (u : K) (t : Fin 3) : ℂ[X] :=
  let S := signature t
  let P := evaluate q u S.P
  let Pstar := evaluate q u (star S.P)
  let M := evaluate q u S.M
  let Mstar := evaluate q u (star S.M)
  C P*X^6+C (Pstar-P*M)*X^5+C (P^2-Pstar*M)*X^4+
    C (P*Mstar-Pstar^2)*X^2+C (Pstar*Mstar-P)*X-C Pstar

theorem physical_U_factored (q : C22ProjectiveRoot) (u : K) (t : Fin 3) :
    physicalU q u t =
      (C (evaluate q u (signature t).P)*X + C (evaluate q u (star (signature t).P))) *
        physicalQC q u t := by
  unfold physicalU physicalQC
  simp only [map_sub,map_mul,map_pow]
  ring

theorem physical_U_support (q : C22ProjectiveRoot) (u : K) (t : Fin 3) :
    (physicalU q u t).support ⊆ majorityPowers := by
  intro j hj
  by_contra bad
  have off (k : ℕ) (hk : k ∈ majorityPowers) : j ≠ k := by
    intro h
    exact bad (h.symm ▸ hk)
  have zero : (physicalU q u t).coeff j = 0 := by
    simp only [physicalU,coeff_add,coeff_sub,coeff_C_mul,coeff_X_pow,
      ite_eq_right (off 6 (by decide)),ite_eq_right (off 5 (by decide)),
        ite_eq_right (off 4 (by decide)),
      ite_eq_right (off 2 (by decide)),coeff_X,ite_eq_right (off 1 (by decide)),coeff_C,
      ite_eq_right (off 0 (by decide)),mul_zero,zero_add,sub_zero]
  exact (mem_support_iff.mp hj) zero

theorem physical_U_ne (q : C22ProjectiveRoot) (u : K) (hu : u ≠ 0) (t : Fin 3) :
    physicalU q u t ≠ 0 := by
  intro eq
  have e := congrArg (fun p : ℂ[X] => p.coeff 6) eq
  have h : (physicalU q u t).coeff 6 = evaluate q u (signature t).P := by
    simp [physicalU,coeff_C_mul,coeff_X_pow,-map_sub]
  rw [h,coeff_zero] at e
  exact physical_P_ne q u hu t e

private theorem read_remainder_at (q : C22ProjectiveRoot) (u : K) (t : Fin 3) (x : ℂ)
    (hx : (physicalQN q u t).eval x = 0) :
    read (fun d => evaluate q u (groupRemainder (signature t) d)) x =
      (physicalU q u t).eval x := by
  let S := signature t
  let J := evaluate q u S.J
  let Js := evaluate q u (star S.J)
  let Kc := evaluate q u S.Kc
  have hN : x^3-J*x^2+Kc*Js*x-Kc = 0 := by
    simpa [physicalQN,S,J,Js,Kc,eval_times] using hx
  let R := remainderPower J Js Kc
  have rr (n : ℕ) : read (R n) x = x^n := read_remainderPower J Js Kc x hN n
  let P := evaluate q u S.P
  let Ps := evaluate q u (star S.P)
  let M := evaluate q u S.M
  let Ms := evaluate q u (star S.M)
  calc
    _ = P*read (R 6) x + (Ps-P*M)*read (R 5) x + (P^2-Ps*M)*read (R 4) x +
       (P*Ms-Ps^2)*read (R 2) x + (Ps*Ms-P)*read (R 1) x-Ps*read (R 0) x := by
      simp only [read,groupRemainder,eval_plus,eval_minus,eval_times,eval_groupPower,
        R,P,Ps,M,Ms,J,Js,Kc,S]
      ring
    _ = _ := by
      rw [rr 6,rr 5,rr 4,rr 2,rr 1,rr 0]
      simp [physicalU,P,Ps,M,Ms,S]

/-- Exact same-q polynomial certificate: the majority coefficients live in
0,1,2,4,5,6 and the minority coefficients live in 0,6 or 1,5.
The two original signed equations hold pointwise on the native chart. -/
theorem physical_signed_polynomials (q : C22ProjectiveRoot) (u : K) (hu : u ≠ 0)
    (t : Fin 3) :
    ∃ A B : ℂ[X], A.support ⊆ majorityPowers ∧
      B.support ⊆ ({(lowPower t).val,highPower t} : Finset ℕ) ∧
      (A ≠ 0 ∨ B ≠ 0) ∧
      (∀ x ∈ skewCChart t, A.eval (phase q (u*x))+B.eval (phase q (u*x)) = 0) ∧
      (∀ x ∈ skewNChart t, A.eval (phase q (u*x))-B.eval (phase q (u*x)) = 0) := by
  classical
  let S := signature t
  let U := physicalU q u t
  let Cnodes := (skewCChart t).image (fun x => phase q (u*x))
  let Nnodes := (skewNChart t).image (fun x => phase q (u*x))
  let R := fun d => evaluate q u (groupRemainder S d)
  let T := remainderPower (evaluate q u S.J) (evaluate q u (star S.J))
      (evaluate q u S.Kc) (highPower t)
  have nRoot (x : ℂ) (hx : x ∈ Nnodes) : (physicalQN q u t).eval x = 0 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact physical_N_at_node q u t hj
  have hR : ∀ x ∈ Nnodes, U.eval x = read R x :=
    fun x hx => (read_remainder_at q u t x (nRoot x hx)).symm
  have hT : ∀ x ∈ Nnodes, x^(highPower t) = read T x := by
    intro x hx
    have root := nRoot x hx
    have root' : x^3-evaluate q u S.J*x^2+
       evaluate q u S.Kc*evaluate q u (star S.J)*x-evaluate q u S.Kc = 0 := by
      simpa [physicalQN,S,eval_times] using root
    exact (read_remainderPower _ _ _ x root' _).symm
  have hv : ∃ a b, a ∈ skewNChart t ∧ b ∈ skewNChart t ∧ a ≠ b := by
    fin_cases t <;> decide
  obtain ⟨a,b,ha,hb,hab⟩ := hv
  have diff : (highPower t : K) ≠ ((lowPower t).val : K) := by fin_cases t <;> decide
  have ki : lowPower t ≠ comparisonIndex t := by fin_cases t <;> decide
  have kt : lowPower t ≠ 2 := by fin_cases t <;> decide
  have it : comparisonIndex t ≠ 2 := by fin_cases t <;> decide
  obtain ⟨r,s,interp⟩ := interpolate_residue Nnodes U R T (lowPower t) (comparisonIndex t)
    (highPower t) ki kt it hR hT (native_specialized_cross q u t)
    (native_pair_powers_independent q (skewNChart t) u hu _ _ diff a b ha hb hab)
  have atC : ∀ x ∈ Cnodes, U.eval x = 0 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    rw [show U = (C (evaluate q u S.P)*X + C (evaluate q u (star S.P))) *
      physicalQC q u t from physical_U_factored q u t,eval_mul,physical_C_at_node q u t hj,mul_zero]
  let B := C (r/2)*X^(lowPower t).val+C (s/2)*X^(highPower t)
  let A := U-B
  have ⟨okC,okN,nz⟩ := signed_from_interpolation Cnodes Nnodes U (lowPower t).val (highPower t)
    r s (by norm_num) atC interp (physical_U_ne q u hu t)
  have bs : B.support ⊆ ({(lowPower t).val,highPower t} : Finset ℕ) := by
    intro j hj
    by_contra off
    have lo : j ≠ (lowPower t).val := fun e => off (by simp [e])
    have hi : j ≠ highPower t := fun e => off (by simp [e])
    exact (mem_support_iff.mp hj) (by simp [B,coeff_C_mul,coeff_X_pow,lo,hi])
  have subp : ({(lowPower t).val,highPower t} : Finset ℕ) ⊆ majorityPowers := by
    fin_cases t <;> decide
  have as : A.support ⊆ majorityPowers := by
    intro j hj
    by_contra off
    have u0 : U.coeff j = 0 := by
      by_contra e
      exact off (physical_U_support q u t (mem_support_iff.mpr e))
    have b0 : B.coeff j = 0 := by
      by_contra e
      exact off (subp (bs (mem_support_iff.mpr e)))
    exact (mem_support_iff.mp hj) (by simp [A,u0,b0])
  exact ⟨A,B,as,bs,nz,
    fun x hx => okC _ (Finset.mem_image_of_mem _ hx),
    fun x hx => okN _ (Finset.mem_image_of_mem _ hx)⟩

end RF.CyclicRootRoles.At22.SkewPositive
