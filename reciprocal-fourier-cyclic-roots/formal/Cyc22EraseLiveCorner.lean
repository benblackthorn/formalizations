module

public import Cyc22EraseLiveCost

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
open scoped BigOperators Classical
open Split (layer tag in_layer component)
open Split.Dyad (chi)

variable {q : ℂ} {M : Finset Key} {Y : Finset G} {h w : G → ℂ}
    {K : Type} [CommRing K] {I H : Suit}

/-- Double difference with respect to the two base positions. -/
@[expose] def corner (B : Key → Key → K) (I H : Suit) (y i : Key) :=
  (B y i - B y I.a) - (B H.a i - B H.a I.a)

/-- Weighted row contraction over the three nonbase columns. -/
@[expose] def test (B : Key → Key → K) (I : Suit) (z : Key → K) (y : Key) :=
  B y I.b * z I.b + B y I.c * z I.c + B y I.d * z I.d

theorem subtotal (B : Key → Key → K) (f : I.Proper) (z : Key → K)
    (zero : (∑ i ∈ I.keys, z i) = 0) (y : Key) :
    (∑ i ∈ I.keys, B y i*z i) = test (fun t i => B t i - B t I.a) I z y := by
  rw [I.total f] at zero ⊢
  have front : z I.a = -(z I.b + (z I.c + z I.d)) := eq_neg_of_add_eq_zero_left zero
  rw [front,test]
  ring

theorem hinge (B : Key → Key → K) (f : I.Proper) (z : Key → K)
    (zero : (∑ i ∈ I.keys, z i) = 0)
    (same : ∀ y ∈ H.keys, (∑ i ∈ I.keys, B y i*z i) = (∑ i ∈ I.keys, B H.a i*z i))
    (y : Key) (sel : y ∈ H.keys) :
    test (corner B I H) I z y = 0 := by
  have e := same y sel
  rw [subtotal B f z zero y,subtotal B f z zero H.a] at e
  calc
    _ = test (fun t i => B t i - B t I.a) I z y -
        test (fun t i => B t i - B t I.a) I z H.a := by
          unfold test corner; ring
    _ = 0 := sub_eq_zero.mpr e

theorem true_sum (hq : IsPrimitiveRoot q 22) (off : 0 ∉ M) (line : Lines q (rows M) Y h w) :
    (∑ i ∈ layer Y true, component w true i) = 0 := by
  have mem := Split.present (A := rows M) line.2.1 line.2.2.2
  have sel : 0 ∈ Split.vacant (rows M) := by
    change 0 ∈ Split.paired (rows M)
    erw [Split.paired,Split.vacant,Finset.mem_inter,in_layer,in_layer,rows_at,rows_at]
    change (0 : Key) ∉ insert 1 M ∧ (0 : Key) ∈ insert 0 M
    simp [off]
    decide
  have zero := Split.empty_key hq mem true 0 sel
  erw [component_modes hq line true (0 : Key)] at zero
  simp only [tone,zero_mul,LiveTwo.chi_zero,one_mul] at zero
  exact zero

theorem along_right (hq : IsPrimitiveRoot q 22) (no : 0 ∉ M) (off : 1 ∉ M)
    (line : Lines q (rows M) Y h w) (labels : Fields Y I H) (f : I.Proper) :
    ∀ y ∈ H.keys, test (corner (cost (chi q) M) I H) I (component w true) y = 0 := by
  refine hinge (H := H) (cost (chi q) M) f (component w true) ?_ ?_
  · rw [← labels.1]
    exact true_sum hq no line
  · intro y sel
    have base : H.a ∈ H.keys := by simp [Suit.keys]
    rw [← labels.2] at sel base
    rw [← labels.1,right_ledger hq off line sel,right_ledger hq off line base]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Deck
end
