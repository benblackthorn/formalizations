module

public import Cyc22ZeroRepeatSkewRankReceiver
public import Cyc22ZeroRepeatSkewSignedPolynomials

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Polynomial
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (parity residue phase phase_add phase_zero opp opp_ne)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
  (skewCChart skewNChart)
open scoped BigOperators

/-- Evaluate a polynomial over the actual allowed support, adding zero
coefficients only. This is not a quotient of the original tagged rows. -/
theorem evaluate_on_support (P : ℂ[X]) (s : Finset ℕ) (hs : P.support ⊆ s)
    (q : C22ProjectiveRoot) (u c : K) :
    P.eval (phase q (u*c)) =
      ∑ i : ↥s, P.coeff i.val * phase q (u*((i.val : K)*c)) := by
  classical
  rw [eval_eq_sum, Polynomial.sum_def]
  calc
    _ = ∑ i ∈ s, P.coeff i*(phase q (u*c))^i := by
      apply Finset.sum_subset hs
      intro i _ hi
      rw [notMem_support_iff.mp hi,zero_mul]
    _ = ∑ i : ↥s, P.coeff i.val*(phase q (u*c))^i.val :=
      (Finset.sum_coe_sort _ _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [phase_natPower]
      congr 2; ring

/-- Convert the exact A/B polynomial witness into the native left kernel
on the *actual* tagged row order. Caller supplies the literal row and column
coordinate readbacks, not a normalized kernel or a conjectural count. -/
theorem original_rank_drop_of_polynomials
    (q : C22ProjectiveRoot) (U V : Finset (Fin 22))
    (α β : Fin 2) (oR oC scale m : K) (t : Fin 3) (hu : scale*m ≠ 0)
    (e : ↥U ≃ (↥majorityPowers ⊕ ↥({(lowPower t).val,highPower t} : Finset ℕ)))
    (rMajor : ∀ d : ↥majorityPowers, parity (e.symm (.inl d)).val = α)
    (rMinor : ∀ d : ↥({(lowPower t).val,highPower t} : Finset ℕ),
      parity (e.symm (.inr d)).val = opp α)
    (readMajor : ∀ d : ↥majorityPowers,
      residue (e.symm (.inl d)).val = oR+scale*(d.val : K))
    (readMinor : ∀ d : ↥({(lowPower t).val,highPower t} : Finset ℕ),
      residue (e.symm (.inr d)).val = oR+scale*(d.val : K))
    (c : ↥V → K) (colRead : ∀ j, residue j.val = oC+m*c j)
    (chartC : ∀ j, parity j.val = β → c j ∈ skewCChart t)
    (chartN : ∀ j, parity j.val ≠ β → c j ∈ skewNChart t) :
    (c22OrderedFourierMinor q U V).rank < U.card := by
  classical
  let YA := majorityPowers
  let YB : Finset ℕ := {(lowPower t).val,highPower t}
  obtain ⟨A,B,hA,hB,nz,plus,minus⟩ := physical_signed_polynomials q (scale*m) hu t
  let r : ↥U → K := fun i => Sum.elim (fun x : ↥YA => (x.val : K))
    (fun x : ↥YB => (x.val : K)) (e i)
  let a : ↥U → ℂ := fun i => Sum.elim (fun x : ↥YA => A.coeff x.val)
    (fun x : ↥YB => B.coeff x.val) (e i)
  have R (i : ↥U) : residue i.val = oR+scale*r i := by
    obtain ⟨j,rfl⟩ := e.symm.surjective i
    rcases j with d | d
    · simpa only [r,e.apply_symm_apply,Sum.elim_inl] using readMajor d
    · simpa only [r,e.apply_symm_apply,Sum.elim_inr] using readMinor d
  have has : ∃ i, a i ≠ 0 := by
    by_contra no
    have af (i : ↥U) : a i = 0 := by
      by_contra h
      exact no ⟨i,h⟩
    have allA : A = 0 := by
      ext d
      rw [coeff_zero]
      by_cases hd : d ∈ YA
      · simpa only [a,e.apply_symm_apply,Sum.elim_inl] using af (e.symm (.inl ⟨d,hd⟩))
      · exact notMem_support_iff.mp (fun h => hd (hA h))
    have allB : B = 0 := by
      ext d
      rw [coeff_zero]
      by_cases hd : d ∈ YB
      · simpa only [a,e.apply_symm_apply,Sum.elim_inr] using af (e.symm (.inr ⟨d,hd⟩))
      · exact notMem_support_iff.mp (fun h => hd (hB h))
    exact nz.elim (fun h => h allA) (fun h => h allB)
  apply original_rank_drop_of_signed_wave q U V α β oR oC scale m r c R colRead a has
  intro j
  let φ := phase q ((scale*m)*c j)
  let ι : ℂ := if parity j.val = β then 1 else -1
  let integrand := fun i : ↥U =>
    a i*normalizedSign α β i.val j.val*phase q ((scale*m)*(r i*c j))
  have major :
      (∑ d : ↥YA, integrand (e.symm (.inl d))) = A.eval φ := by
    simp only [integrand,a,r,e.apply_symm_apply,Sum.elim_inl,normalizedSign,
      rMajor,ite_true,mul_one]
    exact (evaluate_on_support A YA hA q (scale*m) (c j)).symm
  have minor :
      (∑ d : ↥YB, integrand (e.symm (.inr d))) = ι*B.eval φ := by
    simp only [integrand,a,r,e.apply_symm_apply,Sum.elim_inr,normalizedSign,
      rMinor,ite_eq_right (opp_ne α)]
    rw [evaluate_on_support B YB hB q (scale*m) (c j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [ι]
    ring
  change (∑ i : ↥U, integrand i) = 0
  calc
    _ = ∑ d : ↥YA ⊕ ↥YB, integrand (e.symm d) := (e.symm.sum_comp integrand).symm
    _ = A.eval φ+ι*B.eval φ := by rw [Fintype.sum_sum_type,major,minor]
    _ = _ := by
      by_cases hb : parity j.val = β
      · simpa [φ,ι,hb] using plus (c j) (chartC j hb)
      · simpa [φ,ι,hb,sub_eq_add_neg] using minus (c j) (chartN j hb)

end RF.CyclicRootRoles.At22.SkewPositive
