module

public import RFT31TurnMod
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}

variable {p q d : ℕ} [NeZero p] {R : Type*} [CommRing R] [IsDomain R] [CharP R q]

omit [NeZero p] [IsDomain R] in
theorem no_solid (D : Model K ω B) (f : ↥(integers K) →+* R)
    (s : ZMod p) (hsize : (lane n s).card = q)
    (he : f (column D.vals s) ≠ 0) (c : integers K) :
    tally D s c < q := by
  apply lt_of_not_ge
  intro hbad
  have hs : marks D s c = lane n s :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hsize.le.trans hbad)
  have hh : column D.vals s = (q : integers K) * c := by
    calc
      _ = ∑ _ ∈ lane n s, c := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← hs] at hi
        exact (Finset.mem_filter.mp hi).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,hsize]
  apply he
  rw [hh,map_mul,map_natCast,CharP.cast_eq_zero R q,zero_mul]

omit [NeZero p] in
theorem flat_columns (D : Model K ω B) (hω : IsPrimitiveRoot ω n)
    (hb : fixedOrder B 3) (h0 : profile ω B 0 = 1)
    (f : ↥(integers K) →+* R) (hq : q.Prime) (h3 : ¬q ∣ 3)
    (hc : 3 ∣ q^d+1) (hqp : ¬q ∣ p) (hsize : ∀ s : ZMod p, (lane n s).card = q)
    (he : ∀ s : ZMod p, (p : R)*f (column D.vals s) = f (∑ j, D.vals j)) (s : ZMod p) :
    column D.vals s = column D.vals (0 : ZMod p) := by
  have hf (u : ZMod p) := no_solid D f u (hsize u)
    (nonzero_column D hω hb h0 f u (he u))
  have hp : (p : R) ≠ 0 := mt (CharP.cast_eq_zero_iff R q p).mp hqp
  have hh := mul_left_cancel₀ hp ((he s).trans (he 0).symm)
  rw [column_palette,column_palette]
  apply Finset.sum_congr rfl
  intro c hu
  have hr := residue_counts D hb f hq h3 hc s 0 c (on_palette D hb hu)
    ((hsize s).trans (hsize 0).symm) hh
  rw [Nat.mod_eq_of_lt (hf s c),Nat.mod_eq_of_lt (hf 0 c)] at hr
  rw [hr]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
