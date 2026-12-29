module

public import Cyc22EraseLiveTernTrace

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit Fields)
open Split (layer component in_layer)
open Split.Trace (stripe)
open Split.Dyad (chi)

variable {q : ℂ} {X Y : Finset G} {h w : G → ℂ} {P R : Three} {I H : Suit}
    {K : Type} [CommRing K]

theorem same_dot (H : Suit) (l : Four K) {v w : Key → K}
    (eqn : ∀ i ∈ H.keys, v i = w i) : dot H l v = dot H l w := by
  rw [dot,dot,eqn H.a (by simp [Suit.keys]),eqn H.b (by simp [Suit.keys]),
    eqn H.c (by simp [Suit.keys]),eqn H.d (by simp [Suit.keys])]

theorem each_dot (H : Suit) (l : Four K) (v : Key → Key → K)
    (U : Finset Key) (w : Key → K) :
    dot H l (fun y => ∑ x ∈ U, w x*v x y) = ∑ x ∈ U, w x * dot H l (v x) := by
  simp only [dot,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  ring

theorem reverse_zero (u : Key → K) (R : Three) (H : Suit) {x : Key} (sel : x ∈ R.keys) :
    focus u R.neg H (-x) = 0 := by
  apply zeroAt
  simp only [Three.keys,Finset.mem_insert,Finset.mem_singleton] at sel
  rcases sel with rfl|rfl|rfl <;> simp [Three.neg,Three.keys]

theorem striped (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (atX : Rows X P R) (slots : Fields Y I H) (f : I.Proper) :
    let u := chi q
    let z := pack I (component w true)
    let l := axis u R.neg H
    11 * joint I H z l =
      2*(dot I z (ray u 1)*dot H l (ray u (-1)) +
          dot I z (ray u 10)*dot H l (ray u (-10))) := by
  let u := chi q
  let l := axis u R.neg H
  let k := component w true
  let t := stripe q w true false
  have mem := Split.present (A := X) line.2.1 line.2.2.2
  have off (i : Key) (skip : i ∉ I.keys) : k i = 0 := by
    rw [← slots.1] at skip
    exact Split.on_bit mem true i skip
  have both (x : Key) (yes : x ∈ ({1,10} : Finset Key)) :
      t x = 2*dot I (pack I k) (ray u x) := by
    change t x = 2 * dot I (pack I (component w true)) (ray (chi q) x)
    rw [at_dot hq f line slots]
    apply Split.Trace.stripe_pair hq mem true false
    change Split.tag true x ∈ X
    erw [← in_layer,atX.left]
    change x ∈ insert (1 : Key) (insert 10 P.keys)
    simpa only [Finset.mem_insert,Finset.mem_singleton] using
      (show x = 1 ∨ x = 10 ∨ x ∈ P.keys by
        simp only [Finset.mem_insert,Finset.mem_singleton] at yes
        rcases yes with fst|snd
        · exact Or.inl fst
        · exact Or.inr (Or.inl snd))
  have vanish : (∑ x ∈ R.keys, t x * dot H l (ray u (-x))) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro x hx
    have zero : dot H l (ray u (-x)) = 0 := reverse_zero u R H hx
    rw [zero,mul_zero]
  have a : 1 ∉ insert 10 R.keys := by simp [atX.r1,show (1:Key) ≠ 10 by decide]
  change 11 * joint I H (pack I k) l =
    2*(dot I (pack I k) (ray u 1)*dot H l (ray u (-1)) +
      dot I (pack I k) (ray u 10)*dot H l (ray u (-10)))
  calc
    _ = dot H l (fun y => 11*k y) := by
      rw [← isolate I H f k l off]
      simp only [dot]
      ring
    _ = dot H l (fun y => ∑ x ∈ layer Xᶜ false, t x * ray u (-x) y) :=
      same_dot H l (fun y hy => (lower hq line slots y hy).symm)
    _ = ∑ x ∈ layer Xᶜ false, t x * dot H l (ray u (-x)) :=
      each_dot H l (fun x => ray u (-x)) _ t
    _ = _ := by
      erw [atX.right,Finset.sum_insert a,Finset.sum_insert atX.r10,vanish,
        both 1 (by simp),both 10 (by simp)]
      ring_nf
      rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
