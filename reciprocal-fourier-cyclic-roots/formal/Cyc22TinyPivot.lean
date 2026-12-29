module

public import Cyc22TinySparse

public section

noncomputable section
namespace Cyc22Tiny11
open scoped BigOperators Classical

/-- Pair of predicates on residues distinguished by a Boolean layer index. -/
abbrev Layers := Bool → F → Prop

/-- Presence in at least one of the two residue layers. -/
@[expose] def occurs (S : Layers) (t : F) : Prop := S false t ∨ S true t
/-- Presence in both residue layers. -/
@[expose] def twins (S : Layers) (t : F) : Prop := S false t ∧ S true t
/-- Absence from both residue layers. -/
@[expose] def missing (S : Layers) (t : F) : Prop := ¬ occurs S t

namespace Place

variable {K : Type} [Field K] (P : Place K)

/-- In characteristic two the inverse coefficient is 11⁻¹ = 1.
    Both transforms are positive; the output label is negated exactly once. -/
theorem inverse (f : F → K) (m : F) :
    transform P.z (transform P.z f) (-m) = f m := by
  unfold transform entry
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : F, (∑ a : F, power P.z (a*x) * power P.z (a*(-m))) * f x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm (-m) a]
      ring
    _ = f m := by simp only [P.pulse,ite_mul]; simp

/-- The observations for the inverse minor are the original omitted time keys. -/
theorem complement (V A : Layers) (pick : Picks (missing A) (missing V))
    (f : F → K) (supp : Inside (occurs V) f)
    (van : ∀ a, occurs A a → transform P.z f a = 0) : f = 0 := by
  have ni : Function.Injective (fun t : F => -t) := by
    intro x y h
    exact (neg_neg x).symm.trans ((congrArg (fun t : F => -t) h).trans (neg_neg y))
  have g : transform P.z f = 0 := by
    refine P.sparse pick (fun t => -t) ni (transform P.z f) ?_ ?_
    · intro a ha
      exact van a (by by_contra miss; exact ha miss)
    · intro t ht
      rw [P.inverse]
      exact supp t ht
  funext t
  change f t = 0
  rw [← P.inverse f t,g,transform_zero]

/-- The adjusted column coefficients u,v are indexed respectively by occurring
    and paired time keys; every actual zero row of A is retained. -/
theorem pivot (V A : Layers) (lower : Picks (twins V) (twins A))
    (upper : Picks (missing A) (missing V)) (u v : F → K)
    (hu : Inside (occurs V) u) (hv : Inside (twins V) v)
    (zero : ∀ b a, A b a →
      transform P.z u a + (if b then transform P.z v a else 0) = 0) :
    u = 0 ∧ v = 0 := by
  have hit0 (a : F) (h : A false a) : transform P.z u a = 0 := by
    simpa using zero false a h
  have hit1 (a : F) (h : A true a) :
      transform P.z u a + transform P.z v a = 0 := by
    simpa using zero true a h
  have vv : v = 0 := by
    refine P.sparse lower id (fun _ _ e => e) v hv ?_
    intro a ha
    simpa only [id,hit0 a ha.1,zero_add] using hit1 a ha.2
  refine ⟨P.complement V A upper u hu ?_,vv⟩
  intro a ha
  rcases ha with h | h
  · exact hit0 a h
  · simpa only [vv,transform_zero,add_zero] using hit1 a h

end Place
end Cyc22Tiny11
end
