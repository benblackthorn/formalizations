module

public import RFT31TurnTally

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q d : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R] [CharP R q]

omit [NeZero p] in
theorem square_column (D : Model K ω B) (hb : fixedOrder B 3)
    (f : ↥(integers K) →+* R) (hq : q.Prime) (hc : 3 ∣ q^d+1) (s : ZMod p) :
    f (column (fun j => D.vals j ^ 2) s) = f (column D.vals s) ^ (q ^ d) := by
  let : Fact q.Prime := ⟨hq⟩
  change f (column _ s) = iterateFrobenius R q d (f (column D.vals s))
  simp only [column,map_sum,map_pow]
  apply Finset.sum_congr rfl
  intro j _
  exact (frob_letter hc (show f (D.vals j)^3 = 1 by rw [← map_pow,D.cubic hb,map_one])).symm

omit [NeZero p] in
theorem residue_counts (D : Model K ω B) (hb : fixedOrder B 3)
    (f : ↥(integers K) →+* R) (hq : q.Prime) (h3 : ¬q ∣ 3)
    (hc : 3 ∣ q^d+1) (s t : ZMod p) (c : integers K) (hu : c^3 = 1)
    (hsize : (lane n s).card = (lane n t).card)
    (he : f (column D.vals s) = f (column D.vals t)) :
    tally D s c % q = tally D t c % q := by
  have hm := congrArg f (moment_read D hb s c hu)
  have ht := congrArg f (moment_read D hb t c hu)
  have hthree : f 3 = 3 := by simpa only [Nat.cast_ofNat] using map_natCast f 3
  simp only [map_mul,map_add,map_natCast,hthree,square_column D hb f hq hc] at hm ht
  rw [hsize,he,← ht] at hm
  have hz : (3 : R) ≠ 0 := by
    have h := mt (CharP.cast_eq_zero_iff R q 3).mp h3
    simpa only [Nat.cast_ofNat] using h
  exact (CharP.natCast_eq_natCast R q).mp (mul_right_cancel₀ hz hm)

omit [NeZero p] in
theorem nonzero_column (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1)
    (f : ↥(integers K) →+* R) (s : ZMod p)
    (he : (p : R)*f (column D.vals s) = f (∑ j, D.vals j)) :
    f (column D.vals s) ≠ 0 := by
  have hv : (∑ j, D.vals j) * (∑ j, D.vals j ^ 2) = 1 := by
    have hh : readW D 0 = 1 := Subtype.ext ((read_coe D hω hb 0).trans h0)
    simpa [readW,weight,wave] using hh
  intro hz
  have h := congrArg f hv
  rw [map_mul,← he,hz,mul_zero,zero_mul,map_one] at h
  exact zero_ne_one h

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
