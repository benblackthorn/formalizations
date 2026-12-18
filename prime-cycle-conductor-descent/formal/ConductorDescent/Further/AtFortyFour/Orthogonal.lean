module

public import ConductorDescent.Further.AtFortyFour.Fibres.LagMoment
import ConductorDescent.Further.AtFortyFour.Fibres.Separate

/-!
# Orthogonality of the digit coefficients

After removing the constant term, the smaller row has no terms below
degree p. Its product has no term below degree 2p. At the identity
lag the corrected sum need not vanish, but every difference exponent
can be taken to be the alphabet order.
-/

public section

namespace ConductorDescent.FortyFour

open Finset MonoidAlgebra

variable {p n : ℕ} {G : Type*} [Fintype G] [CommGroup G]

private theorem zero_at_multiple (hp : p.Prime) {x i : ℕ} (hx : p ∣ x) (hi : i < p) :
    coeffAt p i x = 0 := by
  by_cases h : i = 0
  · simp [h, coeffAt]
  rw [coeffAt, ite_eq_right h, choose_digit hp x hi, Nat.mod_eq_zero_of_dvd hx,
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero h), Nat.cast_zero]

private theorem lower_zero (H : Higher p n G) {k : ℕ} (hk : k < 2 * p) :
    lagMoment p H.low k = 0 := by
  apply Finset.sum_eq_zero
  rintro ⟨i, j⟩ mem
  have eq : i+j = k := mem_antidiagonal.mp mem
  apply MonoidAlgebra.ext
  ext t
  rw [read_product]
  simp only [coeff_zero, zero_apply]
  apply Finset.sum_eq_zero
  intro x _
  rcases show i < p ∨ j < p by omega with l | l
  · rw [zero_at_multiple H.prime (H.lower x) l, zero_mul]
  have hd := Nat.dvd_sub (dvd_pow_self p (Nat.succ_ne_zero (n+1))) (H.lower (x*t))
  rw [zero_at_multiple H.prime hd l, mul_zero]

private theorem high_zero (H : Higher p n G) {k : ℕ} (hk : k < 2 * p) :
    lagMoment p H.high k = 0 := by
  by_cases z : k = 0
  · subst k
    apply MonoidAlgebra.ext
    ext t
    simp [lagMoment, read_product, coeffAt]
  have pos := Nat.pos_of_ne_zero z
  apply MonoidAlgebra.ext
  ext t
  rw [read_lagMoment H.prime H.bound H.primitive H.high H.pair.2.2 t pos hk]
  simp only [coeff_zero, zero_apply]
  by_cases ht : t = 1
  · subst t
    have van : ((p ^ (n+2)).choose k : ZMod p) = 0 := by
      exact choose_order H.prime hk pos
    simp [van]
  have hs := transfer_lag H.primitive H.low H.high (fun _ => rfl) (fun _ => rfl)
    (H.pair.1.2.2 t ht) (fun a => (a.choose k : ZMod p))
    (zero_moments H.prime H.bound H.primitive hk)
  simp only [Nat.choose_eq_zero_of_lt pos, Nat.cast_zero, zero_add] at hs
  rw [← read_lagMoment H.prime H.bound H.primitive H.low H.pair.2.1 t pos hk,
    lower_zero H hk, coeff_zero, zero_apply, zero_add] at hs
  exact hs

theorem binomial_overlap (H : Higher p n G) {i j : ℕ} (hi : i < p) (hj : j < p) (t : G) :
    ∑ x, coeffAt p i (H.high x).val *
      coeffAt p j (p ^ (n+2) - (H.high (x*t)).val) = 0 := by
  let u := fun a => back (fun x => coeffAt p a (H.high x).val)
  let v := fun b => direct (fun x => coeffAt p b (p ^ (n+2) - (H.high x).val))
  have h := separate (square_zero H.prime H.small H.size) u v
    (n := 2*p) (fun _ h => high_zero H h) i j (by omega)
  rw [← read_product (fun x => coeffAt p i (H.high x).val)
    (fun x => coeffAt p j (p ^ (n+2) - (H.high x).val))]
  exact (congrArg (fun a : MonoidAlgebra (ZMod p) G => a.coeff t) h).trans rfl

end ConductorDescent.FortyFour
