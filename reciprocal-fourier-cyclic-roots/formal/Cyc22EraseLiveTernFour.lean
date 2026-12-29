module

public import Cyc22EraseLiveTernLaplace

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Deck (Suit)

variable {K : Type} [CommRing K]

/-- Function value at a product of two keys. -/
@[expose] def ray (u : Key → K) (x i : Key) := u (x*i)

/-- Cofactor vector of three character rows on a suit. -/
@[expose] def axis (u : Key → K) (P : Three) (I : Suit) :=
  cof I (ray u P.a) (ray u P.b) (ray u P.c)

/-- Evaluation of the cofactor vector against an additional character row. -/
@[expose] def focus (u : Key → K) (P : Three) (I : Suit) (x : Key) :=
  dot I (axis u P I) (ray u x)

/-- Point indicator used in sampling the four coefficients. -/
@[expose] def pulse (i y : Key) : K := if y=i then 1 else 0

/-- Value selected from the coefficients on a suit by an indicator. -/
@[expose] def sample (I : Suit) (z : Four K) (i : Key) : K := dot I z (pulse i)

/-- Pairing of the first coefficients with samples from the second suit. -/
@[expose] def joint (I H : Suit) (z l : Four K) := dot I z (sample H l)

theorem zeroAt (u : Key → K) (P : Three) (I : Suit) {x : Key} (hx : x ∈ P.keys) :
    focus u P I x = 0 := by
  have dots := annihilate I (ray u P.a) (ray u P.b) (ray u P.c)
  simp only [Three.keys,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact dots.1
  · exact dots.2.1
  · exact dots.2.2

theorem isolate (I : Suit) (H : Suit) (f : I.Proper)
    (z : Key → K) (l : Four K) (off : ∀ i, i ∉ I.keys → z i = 0) :
    dot H l z = joint I H (pack I z) l := by
  have sel (y : Key) : dot I (pack I z) (pulse y) = z y := by
    rw [on_keys I f]
    by_cases yes : y ∈ I.keys
    · rw [Finset.sum_eq_single_of_mem y yes]
      · simp [pulse]
      · intro x _ ne
        simp [pulse,ne]
    rw [off y yes]
    exact Finset.sum_eq_zero (fun x hx => by
      have ne : x ≠ y := by intro eq; rw [eq] at hx; exact yes hx
      simp [pulse,ne])
  calc
    _ = dot H l (fun y => dot I (pack I z) (pulse y)) := by
      rw [show (fun y => dot I (pack I z) (pulse y)) = z from funext sel]
    _ = _ := by
      have sym (x y : Key) : pulse (K := K) x y = pulse y x := by
        by_cases e : x = y
        · rw [e]
        simp [pulse,e,Ne.symm e]
      simp only [joint,dot,pack,sample,sym I.a,sym I.b,sym I.c,sym I.d]
      ring

theorem dual_dot (I : Suit) (z : Four K) (f g : Key → K) (a b : K) :
    dot I z (fun i => a*f i + b*g i) = a*dot I z f + b*dot I z g := by
  unfold dot
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
