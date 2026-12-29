module

public import Cyc22BandEightOneRepeatNormalizedB3Kernel
public import Cyc22BandEightConstantRank
public import Cyc22SquareNullity

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open scoped BigOperators Matrix
open Polynomial
open ZeroRepeat (inverseEvaluationRoot)
open Legendre.Kary.Signed.Laurent.FourierNewton
open AdjFold.Twelve
local notation "keyResidue" => AdjFold.Twelve.residue
open AdjFold.Twelve.DoubleIndex (fork)
open BandEight.ConstantFourier (pick gather opposite_bit)

private theorem oneRepeat_bit_ne (e : Fin 2) : bit e≠0 := by
  fin_cases e <;> simp [bit_zero,bit_one]

private theorem oneRepeat_bit_sq (e : Fin 2) : bit e*bit e=1 := by
  fin_cases e <;> simp [bit_zero,bit_one]

/-- Converse physical rank receiver for the actual two sheets. Shared keys
make two separate column comparisons; no sign chosen solely by residue. -/
theorem original_rank_drop_of_one_repeat_signed_line
    (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2)
    (a b : K → ℂ)
    (ha : ∀ x, x ∉ keys U α → a x=0)
    (hb : ∀ x, x ∉ keys U (opp α) → b x=0)
    (sc : ∀ v ∈ keys V β, signal q a v+signal q b v=0)
    (sn : ∀ v ∈ keys V (opp β), signal q a v-signal q b v=0)
    (live : ∃ x, a x≠0 ∨ b x≠0) :
    (c22OrderedFourierMinor q U V).rank < U.card := by
  classical
  let B : K → ℂ := fun x => bit β*b x
  have hB : ∀ x, x ∉ keys U (opp α) → B x=0 := by
    intro x nx
    simp [B,hb x nx]
  apply (positive_entry_drop q U V).mpr
  refine ⟨fun i => pick α a B i.val,?_,?_⟩
  · obtain ⟨x,na | nb⟩ := live
    · have hx : x ∈ keys U α := by by_contra h; exact na (ha x h)
      refine ⟨⟨site α x,mem_keys.mp hx⟩,?_⟩
      change pick α a B (site α x) ≠ 0
      rw [pick,parity_site,residue_site,ite_eq_left rfl]
      exact na
    · have hx : x ∈ keys U (opp α) := by by_contra h; exact nb (hb x h)
      refine ⟨⟨site (opp α) x,mem_keys.mp hx⟩,?_⟩
      change pick α a B (site (opp α) x) ≠ 0
      rw [pick,parity_site,residue_site,ite_eq_right (opp_ne α)]
      exact mul_ne_zero (oneRepeat_bit_ne β) nb
  · intro j
    let F : Fin 2 → K → ℂ := fun e x => sign e (parity j.val)*phase q (x*keyResidue j.val)
    change (∑ i : ↥U,pick α a B i.val*F (parity i.val) (keyResidue i.val))=0
    rw [gather ha hB F]
    have factor (u : K → ℂ) (t : ℂ) :
        (∑ x : K,u x*(t*phase q (x*keyResidue j.val)))=t*signal q u (keyResidue j.val) := by
      rw [signal,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    have scale : signal q B (keyResidue j.val)=bit β*signal q b (keyResidue j.val) := by
      simp only [signal,B,mul_assoc,Finset.mul_sum]
    dsimp only [F]
    rw [factor,factor,scale,sign_opp]
    have hj := key_read j
    rcases fork (parity j.val) β with e | e
    · rw [e] at hj ⊢
      have h := sc _ hj
      linear_combination (sign α β)*h +
        sign α β*signal q b (keyResidue j.val)*(oneRepeat_bit_sq β)
    · rw [e] at hj ⊢
      rw [opposite_bit]
      have h := sn _ hj
      linear_combination (sign α (opp β))*h -
        sign α (opp β)*signal q b (keyResidue j.val)*(oneRepeat_bit_sq β)

/-- Original same-q symmetry, restricted to rank only. No assertion about
support or isolated rows after swapping the eight-site shores. -/
theorem oneRepeat_rank_swap (q : C22ProjectiveRoot) (U V : Shore) :
    (c22OrderedFourierMinor q V U).rank=(c22OrderedFourierMinor q U V).rank := by
  have e : c22OrderedFourierMinor q V U=(c22OrderedFourierMinor q U V)ᵀ := by
    ext j i
    change c22OrderedFourierMinor q V U j i=c22OrderedFourierMinor q U V i j
    rw [entry,entry,show sign (parity j.val) (parity i.val)=
      sign (parity i.val) (parity j.val) by unfold sign; rw [Nat.mul_comm],
      show keyResidue j.val*keyResidue i.val=keyResidue i.val*keyResidue j.val by ring]
  rw [e,Matrix.rank_transpose]

/-- Actual physical positivity in each order, given that order's independent
structural Fits. The determinant drop is transported at the same q, while
the support and isolation data are deliberately outside this endpoint. -/
theorem oneRepeat_positive_in_both_orders
    (q : C22ProjectiveRoot) {U V : Shore}
    (cardU : U.card=8) (cardV : V.card=8)
    (fit : Fits (U,V)) (fitSwap : Fits (V,U))
    (drop : (c22OrderedFourierMinor q U V).rank<U.card) :
    (U,V) ∈ positiveSites q 8 8 ∧ (V,U) ∈ positiveSites q 8 8 := by
  have loss1 : 0<loss q (sites (U,V)) := by
    rw [loss_sites]
    change 0<(U.card : ℤ)-((c22OrderedFourierMinor q U V).rank : ℤ)
    omega
  have loss2 : 0<loss q (sites (V,U)) := by
    rw [loss_sites]
    change 0<(V.card : ℤ)-((c22OrderedFourierMinor q V U).rank : ℤ)
    rw [oneRepeat_rank_swap q U V]
    omega
  constructor
  · rw [positiveSites, Finset.mem_filter]
    exact ⟨mem_shape.mpr ⟨cardU,cardV⟩,fit,loss1⟩
  · rw [positiveSites, Finset.mem_filter]
    exact ⟨mem_shape.mpr ⟨cardV,cardU⟩,fitSwap,loss2⟩

/-- Exact determinant-to-positivity receiver on original ordered masks.
The fibres and vectors are linked to the same `keys` on both shores.
Both Fits follow from the exact original width/count data, not from
formal rank or circular arithmetic. -/
theorem oneRepeat_positive_both_of_original_integral_zero
    (q : C22ProjectiveRoot) {U V : Shore} (α β : Fin 2) (h l r : K) (lr : l≠r)
    (cardU : U.card=8) (cardV : V.card=8)
    (majorU : majority U=6) (majorV : majority V=5)
    (doubleU : doubles U=0) (doubleV : doubles V=1)
    (short : keys U (opp α)={l,r}) (shared : keys V β ∩ keys V (opp β)={h})
    (z : Fin 5 ≃ ↥((keys U α)ᶜ))
    (a : Fin 4 ≃ ↥(ZeroRepeat.omittedCols (keys V β) (keys V (opp β))))
    (d : aeval (inverseEvaluationRoot q)
      (integralBordered (keys V (opp β)) h l r z a).det=0) :
    (U,V) ∈ positiveSites q 8 8 ∧ (V,U) ∈ positiveSites q 8 8 := by
  have f : Fits (U,V) := by
    change majority U+doubles V ≤ V.card ∧ doubles U+majority V ≤ V.card
    rw [majorU,majorV,doubleU,doubleV,cardV]
    decide
  have ft : Fits (V,U) := by
    change majority V+doubles U ≤ U.card ∧ doubles V+majority U ≤ U.card
    rw [majorU,majorV,doubleU,doubleV,cardU]
    decide
  obtain ⟨g,live,eq⟩ := bordered_kernel_of_integral_eval_zero q h l r lr z a d
  obtain ⟨A,B,ha,hb,sc,sn,nz⟩ := original_signed_line_of_bordered_kernel q
    (keys U α) (keys V β) (keys V (opp β)) h l r lr shared g live eq
  rw [← short] at hb
  exact oneRepeat_positive_in_both_orders q cardU cardV f ft
    (original_rank_drop_of_one_repeat_signed_line q α β A B ha hb sc sn nz)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
