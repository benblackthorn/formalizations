module

public import Cyc22EraseLiveTernFour
public import Cyc22EraseLiveTernAlign
public import Cyc22EraseSplitStripe
public import Cyc22EraseLiveTone

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit Fields)
open Split (layer component shortWave)
open Split.Trace (stripe)
open Split.Dyad (chi)

/-- Paired and absent triples with the middle pair adjoined on the indicated layers. -/
structure Rows (X : Finset G) (P R : Three) : Prop where
  doubles : Split.paired X = P.keys
  absent : Split.paired Xᶜ = R.keys
  left : layer X true = insert 1 (insert 10 P.keys)
  right : layer Xᶜ false = insert 1 (insert 10 R.keys)
  p1 : 1 ∉ P.keys
  p10 : 10 ∉ P.keys
  r1 : 1 ∉ R.keys
  r10 : 10 ∉ R.keys

variable {q : ℂ} {X Y : Finset G} {h w : G → ℂ} {P R : Three} {I H : Suit}

theorem three_sum (P : Three) (u : P.Proper) (v : Key → ℂ) :
    (∑ k ∈ P.keys, v k) = v P.a + (v P.b + v P.c) := by
  have b : P.b ∉ ({P.c} : Finset Key) := by simpa using u.2
  rw [Three.keys,Finset.sum_insert u.1,Finset.sum_insert b,Finset.sum_singleton]

theorem at_dot (hq : IsPrimitiveRoot q 22) (f : I.Proper)
    (line : Lines q X Y h w) (slots : Fields Y I H) (x : Key) :
    dot I (pack I (component w true)) (ray (chi q) x) = shortWave q (component w true) x := by
  simp only [component_modes hq line,tone,slots.1]
  exact on_keys I f (component w true) (ray (chi q) x)

theorem hit_row (hq : IsPrimitiveRoot q 22) (f : I.Proper)
    (line : Lines q X Y h w) (atX : Rows X P R) (slots : Fields Y I H)
    {x : Key} (sel : x ∈ P.keys) :
    dot I (pack I (component w true)) (ray (chi q) x) = 0 := by
  rw [at_dot hq f line slots]
  exact Split.empty_key hq (Split.present (A := X) line.2.1 line.2.2.2)
    true x (show x ∈ Split.paired X by rw [atX.doubles]; exact sel)

theorem lower (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (slots : Fields Y I H) (y : Key) (hy : y ∈ H.keys) :
    (∑ k ∈ layer Xᶜ false, stripe q w true false k * ray (chi q) (-k) y) =
      11 * component w true y := by
  have gap : y ∉ layer Y false := by
    erw [← slots.2,bit_compl,Finset.mem_compl] at hy
    exact hy
  have mem := Split.present (A := X) line.2.1 line.2.2.2
  refine Eq.trans ?_ (Split.Trace.stripe_sum hq mem true false y gap)
  refine Finset.sum_congr rfl ?_
  intro x _
  erw [ray,neg_mul,mul_comm x y,mul_comm]
  rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
