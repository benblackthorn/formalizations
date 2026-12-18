module

public import ConductorDescent.Further.AtFortyFour.Adjoint
public import ConductorDescent.Further.AtFortyFour.Higher
import Mathlib.Algebra.Field.ZMod

/-!
# An orthogonal split has no nonempty part of size divisible by p

For a zero ordinary convolution, reduction modulo p sends each phase to
one. With a mask of size divisible by p the resulting identity is that
the square of its indicator vanishes in the time ring.
-/

public section

namespace ConductorDescent.FortyFour

open Finset MonoidAlgebra

variable {G : Type*} [Fintype G] [CommGroup G] {p n : ℕ}

/-- The higher row restricted to the chosen sites and extended by zero in the group algebra. -/
@[expose]
noncomputable def part (H : Higher p n G) (S : G → Prop) [DecidablePred S] :
    MonoidAlgebra ℂ G :=
  direct fun x => if S x then H.root ^ (H.high x).val else 0

private theorem erase (H : Higher p n G) (s : Finset G) (f : G → ℕ)
    (h : ∑ x ∈ s, H.root ^ f x = 0) : (s.card : ZMod p) = 0 := by
  have sum : ∑ x : s, H.root ^ f x = 0 := by
    exact (sum_coe_sort s (fun x => H.root ^ f x)).trans h
  have hk : 0 < 2 * p := by have := H.bound; omega
  have e := zero_moments H.prime H.bound H.primitive hk (fun x : s => f x) sum
  simpa using e

theorem no_part (H : Higher p n G) (S : G → Prop) [DecidablePred S]
    (size : p ∣ (univ.filter S).card)
    (h : part H S * adj (part H (fun x => ¬S x)) = 0) : ∀ x, ¬S x := by
  let m (x) : ZMod p := if S x then 1 else 0
  have total : ∑ x, m x = 0 := by
    rw [← ZMod.natCast_eq_zero_iff] at size
    simpa only [m, Finset.sum_boole] using size
  have hz := remove_adj _ _ h
  have van : direct m ^ 2 = 0 := by
    rw [pow_two]
    apply MonoidAlgebra.ext
    ext t
    let f (x : G) := (H.high x).val + (H.high (x⁻¹*t)).val
    let s := univ.filter fun x => S x ∧ ¬S (x⁻¹*t)
    have sum : ∑ x ∈ s, H.root ^ f x = 0 := by
      refine Eq.trans ?_ (congrArg (fun g : MonoidAlgebra ℂ G => g.coeff t) hz)
      rw [read_convolution, sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases a : S x <;> by_cases b : S (x⁻¹*t) <;> simp [part, read_direct, a, b, f, pow_add]
    have zero := erase H s f sum
    have e : ∑ x, (m x - m x * m (x⁻¹*t)) = 0 := by
      refine Eq.trans ?_ zero
      unfold s
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro x _
      by_cases a : S x <;> by_cases b : S (x⁻¹*t) <;> simp [m, a, b]
    rw [sum_sub_distrib, total, zero_sub, neg_eq_zero] at e
    rw [read_convolution]
    simp only [read_direct, coeff_zero, zero_apply, e]
  have empty := square_zero H.prime H.small H.size _ van
  intro x yes
  have z := congrArg (fun g : MonoidAlgebra (ZMod p) G => g.coeff x) empty
  let : Fact (Nat.Prime p) := ⟨H.prime⟩
  apply (one_ne_zero : (1 : ZMod p) ≠ 0)
  simpa only [read_direct, m, ite_eq_left yes, coeff_zero, zero_apply] using z

end ConductorDescent.FortyFour
