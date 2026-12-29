module

public import Cyc22DigitsLabelCentralFlatJetPairing

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {d b : F} (u : F) (hd : d ≠ 0)

include hd in
theorem pigment (N : Keys) (i : F) :
    ink (changeKeys u d N) (changeKey u d i) = ink N i := by
  simp only [ink,change_mem u hd]

include hd in
theorem pull_pair (f : F → F → ℤ) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f (changeKey u d i) (changeKey u d j) := by
  have hp (g : F → ℤ) : (∑ i, g i) = ∑ i, g (changeKey u d i) :=
    (Equiv.sum_comp (changeEquiv u hd) g).symm
  rw [hp (fun i => ∑ j, f i j)]
  exact Finset.sum_congr rfl (fun i _ => hp _)

include hd in
theorem moved_pair (h b : F) (g : CoeffRow) (N : Keys) (y t : Labels) :
    pairWith g (signedBorder (changeKeys u d N) (changeThree h b y) (changeThree h b t)
      (changeKey u d 0) (changeKey u d 1)) =
      pairWith (fun x => g (driftKey u d h b y t+b*d*x)) (signedBorder N y t 0 1) := by
  simp only [signedBorder,map_sum,multiple_at,Int.cast_id]
  rw [pull_pair u hd (fun i j => ink (changeKeys u d N) i * ink (changeKeys u d N) j *
    pairWith g (crossed (changeThree h b y) (changeThree h b t)
      (changeKey u d 0) (changeKey u d 1) i j))]
  simp only [pigment u hd,crossed_pair]

include hd in
/-- Exact coefficient, retaining the physical first frequency
and the affine labels on both shores. -/
theorem moved_read (h : F) (hb : b ≠ 0) (N : Keys) (y t : Labels) (x : F) :
    signedBorder (changeKeys u d N) (changeThree h b y) (changeThree h b t)
      (changeKey u d 0) (changeKey u d 1) (driftKey u d h b y t+b*d*x) =
      signedBorder N y t 0 1 x := by
  have hs : (fun w => spot (driftKey u d h b y t+b*d*x)
      (driftKey u d h b y t+b*d*w)) = spot x := by
    funext w
    have hi : (driftKey u d h b y t+b*d*x = driftKey u d h b y t+b*d*w) ↔ x = w :=
      ⟨fun e => mul_left_cancel₀ (mul_ne_zero hb hd) (add_left_cancel e),
        fun e => by rw [e]⟩
    simp only [spot,hi]
  rw [← read_all (signedBorder (changeKeys u d N) (changeThree h b y) (changeThree h b t)
      (changeKey u d 0) (changeKey u d 1))
      (driftKey u d h b y t+b*d*x),moved_pair u hd,hs,read_all]

include hd in
theorem move_border_zero (h : F) (hb : b ≠ 0) {N : Keys} {y t : Labels}
    (he : signedBorder (changeKeys u d N) (changeThree h b y) (changeThree h b t)
      u (u+d) = 0) :
    signedBorder N y t 0 1 = 0 := by
  have h₀ : changeKey u d 0 = u := by rw [changeKey,mul_zero,add_zero]
  have h₁ : changeKey u d 1 = u+d := by rw [changeKey,mul_one]
  funext x
  rw [← moved_read u hd h hb N y t x,h₀,h₁,he]; rfl

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
