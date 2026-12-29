module

public import Cyc22EraseLiveTernSigned

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit Fields)
open Split (component in_layer)
open Split.Dyad (chi)

variable {q : ℂ} {X Y : Finset G} {P R : Three} {I H : Suit}
    {K : Type} [CommRing K]

/-- Weighted focus comparison at one key with sampled cofactor correction. -/
@[expose] def compareKey (u : Key → K) (R : Three) (H : Suit) (i : Key) :=
  2 * (ray u 1 i * focus u R.neg H (-1) + ray u 10 i * focus u R.neg H (-10)) -
  11 * sample H (axis u R.neg H) i

/-- Paired focus comparison with a joint cofactor correction. -/
@[expose] def result (u : Key → K) (P R : Three) (I H : Suit) :=
  2 * (focus u P I 1 * focus u R.neg H (-1) + focus u P I 10 * focus u R.neg H (-10)) -
  11 * joint I H (axis u P I) (axis u R.neg H)

theorem align_dot (u : Key → K) (R : Three) (I H : Suit) (z : Four K) :
    dot I z (compareKey u R H) =
      2*(dot I z (ray u 1) * focus u R.neg H (-1) +
        dot I z (ray u 10) * focus u R.neg H (-10)) -
      11 * joint I H z (axis u R.neg H) := by
  simp only [compareKey,joint,dot]
  ring

theorem required (hq : IsPrimitiveRoot q 22) (live : Live q X Y)
    (atX : Rows X P R) (slots : Fields Y I H) (f : I.Proper) :
    result (chi q) P R I H = 0 := by
  obtain ⟨h,w,line⟩ := live.2.2.2
  let u := chi q
  let z := pack I (component w true)
  have nz : z.a ≠ 0 := by
    apply (line.2.1 _).mpr
    erw [← in_layer,slots.1]
    change I.a ∈ I.keys
    simp [Suit.keys]
  have kill (x : Key) (sel : x ∈ P.keys) :
      dot I z (ray u x) = 0 := hit_row hq f line atX slots sel
  have off : dot I z (compareKey u R H) = 0 := by
    rw [align_dot]
    exact sub_eq_zero.mpr (striped hq line atX slots f).symm
  have zt : dot I (axis u P I) (compareKey u R H) * z.a =
      dot I z (compareKey u R H) * (axis u P I).a :=
    laplace I z _ (ray u P.a) (ray u P.b) (ray u P.c)
      (kill P.a (by simp [Three.keys])) (kill P.b (by simp [Three.keys]))
      (kill P.c (by simp [Three.keys]))
  rw [off,zero_mul,align_dot] at zt
  exact (mul_eq_zero.mp zt).resolve_right nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
