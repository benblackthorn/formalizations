module

public import Cyc22DigitsLabelCentralFlatQuadSevenHead

import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {L N : Keys} {v w : F}

/-- Ordered discriminant weight of the indicated variable nodes.
On a doubleton its sign is minus the squared Vandermonde. -/
@[expose] def weight (L N : Keys) : F :=
  ∏ x ∈ N, roots L x * roots (N.erase x) x

theorem weight_one (L : Keys) (v : F) : weight L {v} = roots L v := by
  simp [weight,roots,rootProduct]

theorem weight_two (L : Keys) (hne : v ≠ w) :
    weight L {v,w} = -((v-w)^2 * roots L v * roots L w) := by
  have e : ({v,w} : Keys).erase w = {v} := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun p => p.2.resolve_right p.1
    · exact fun p => ⟨p.symm ▸ hne,Or.inl p⟩
  have e' : ({v,w} : Keys).erase v = {w} := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact fun p => p.2.resolve_left p.1
    · exact fun p => ⟨p.symm ▸ hne.symm,Or.inr p⟩
  have hv : v ∉ ({w} : Keys) := by simpa using hne
  unfold weight
  rw [Finset.prod_insert hv,Finset.prod_singleton,e,e']
  unfold roots rootProduct
  rw [Finset.prod_singleton,Finset.prod_singleton]
  ring

theorem roots_at {S : Keys} (hv : v ∈ S) : roots S v = 0 := by
  unfold roots rootProduct
  rw [← Finset.mul_prod_erase _ _ hv,sub_self,zero_mul]

/-- A local evaluation of the full-field derivative, with no
primitive-root choice and no factorial division. -/
theorem derivative_at (v : F) : roots (Finset.univ.erase v) v = -1 := by
  have hcard : (Finset.univ.erase v).card = 10 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ,ZMod.card]
  have h := (unit_trace.group (Finset.univ.erase v)).first 0 (by omega)
  simp only [pow_zero,mul_one,one_mul] at h
  rw [Finset.sum_eq_single v] at h
  · exact h
  · exact fun i _ hi => roots_at (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
  · exact fun hv => False.elim (hv (Finset.mem_univ v))

theorem roots_outside (hv : v ∈ N) :
    roots Nᶜ v * roots (N.erase v) v = -1 := by
  have hd : Disjoint Nᶜ (N.erase v) := by
    refine Finset.disjoint_left.mpr fun i hi he => ?_
    exact Finset.mem_compl.mp hi (Finset.mem_of_mem_erase he)
  have hu : Nᶜ ∪ N.erase v = Finset.univ.erase v := by
    ext i
    simp only [Finset.mem_union,Finset.mem_erase,Finset.mem_compl,Finset.mem_univ,and_true]
    constructor
    · rintro (h|h)
      · rintro rfl
        exact h hv
      · exact h.1
    · intro h
      exact if a : i ∈ N then Or.inr ⟨h,a⟩ else Or.inl a
  unfold roots rootProduct
  rw [← Finset.prod_union hd,hu]
  exact derivative_at v

theorem roots_erase (hv : v ∈ N) (hw : w ∈ N.erase v) :
    roots (N.erase w) w = (w-v) * roots ((N.erase v).erase w) w := by
  have ho : v ∈ N.erase w := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1.symm,hv⟩
  unfold roots rootProduct
  rw [← Finset.mul_prod_erase _ _ ho,Finset.erase_right_comm]

theorem weight_erase (L : Keys) (hv : v ∈ N) :
    weight L N = (-1:F)^(N.erase v).card * weight L (N.erase v) *
      (roots L v * roots (N.erase v) v ^ 2) := by
  have h :
      (∏ w ∈ N.erase v, roots L w * roots (N.erase w) w) =
      (∏ w ∈ N.erase v, (-1:F)) * roots (N.erase v) v * weight L (N.erase v) := by
    unfold weight roots rootProduct
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    change roots L w * roots (N.erase w) w =
      -1 * (v-w) * (roots L w * roots ((N.erase v).erase w) w)
    rw [roots_erase hv hw]
    ring
  rw [Finset.prod_const] at h
  calc
    weight L N = (roots L v * roots (N.erase v) v) *
        (∏ w ∈ N.erase v, roots L w * roots (N.erase w) w) :=
      (Finset.mul_prod_erase _ (fun x => roots L x * roots (N.erase x) x) hv).symm
    _ = _ := by rw [h]; ring

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
