module

public import RFT21RecurrenceMixedInterface
public import RFT21MinorLettersInterface

public section

/- The equivalence of linear systems is natural over every
   commutative ℂ-algebra, not only at scalar points. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {V : Submodule ℂ (ι → ℂ)} (P : Packing V)
variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem mixed_iff (x d : ι → R) :
    (∀ i, mixed P x d i = 0) ↔ LinearRows V x d := by
  constructor
  · intro h
    have left (c : ι → ℂ) (hc : off V c) : test c x = 0 := by
      have q : test c x - test c (image P.p x) + test c (image P.b (inner P d)) =
          test c (mixed P x d) := by
        simp only [test,mixed,smul_add,smul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib]
      rw [away P.p x c hc,away P.b (inner P d) c hc,sub_zero,add_zero] at q
      rw [q]
      exact Finset.sum_eq_zero fun i _ => by rw [h,smul_zero]
    have gone (i : ι) : image P.b (inner P d) i = 0 := by
      have m := h i
      have li : x i = image P.p x i := congrFun (from_left P left) i
      change (x i - image P.p x i) + image P.b (inner P d) i = 0 at m
      rw [li,sub_self,zero_add] at m
      exact m
    exact ⟨left,from_right P (unpack P _ gone)⟩
  · intro h i
    have li : x i = image P.p x i := congrFun (from_left P h.left) i
    have z : image P.b (inner P d) i = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have n : inner P d k = 0 := h.right (P.b k)
      rw [n,smul_zero]
    rw [mixed,li,sub_self,z,zero_add]

omit [DecidableEq ι] in
theorem mixed_map {B : Type*} [CommRing B] [Algebra ℂ B]
    (f : R →ₐ[ℂ] B) (x d : ι → R) (i : ι) :
    f (mixed P x d i) = mixed P (f ∘ x) (f ∘ d) i := by
  simp only [mixed,image,inner,test,map_add,map_sub,map_sum,map_smul,Function.comp_apply]

theorem bilinear {x d : ι → R} (h : LinearRows V x d) : (∑ i, x i * d i) = 0 :=
  projected h LinearMap.id LinearMap.id

theorem recover_anchor {x d u : ι → R} (o : ι)
    (h : LinearRows V x d) (sum : (∑ i, u i) = 0)
    (except : ∀ i, i ≠ o → x i * d i = u i) : ∀ i, x i * d i = u i := by
  have lhs := bilinear h
  rw [Minor.rest_sum o] at lhs sum
  have rest : (∑ k : Minor.Rest o, x k.val * d k.val) =
      ∑ k : Minor.Rest o, u k.val :=
    Finset.sum_congr rfl fun k _ => except k.val k.property
  rw [rest] at lhs
  intro i
  by_cases hi : i = o
  · subst i
    exact add_right_cancel (lhs.trans sum.symm)
  · exact except i hi

end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
