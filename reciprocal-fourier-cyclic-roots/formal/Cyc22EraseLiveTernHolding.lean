module

public import Cyc22EraseLiveTernMissing

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
open scoped BigOperators Classical
open Split (layer component)
open Split.Dyad (chi)
open Deck (Suit Fields)

variable {X Y : Finset G} {q : ℂ} {P R : Three} {I H : Suit} {h w : G → ℂ}

/-- Triple obtained by setting the last key to ten. -/
@[expose] def Three.adj (P : Three) : Three := ⟨P.a,P.b,10⟩

theorem linked (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (rows : Rows X P R) (slots : Fields Y I H)
    (proper : P.Proper) (apartIH : Disjoint I.keys H.keys) :
    component h true 1 * focus (chi q) P.adj I 1 +
      component h true P.c * focus (chi q) P.adj I P.c = 0 := by
  have off : 1 ∉ insert 10 P.keys := by simp [rows.p1,show (1:Key) ≠ 10 by decide]
  have a := zeroAt (chi q) P.adj I (x := P.a) (by simp [Three.adj,Three.keys])
  have b := zeroAt (chi q) P.adj I (x := P.b) (by simp [Three.adj,Three.keys])
  have ten := zeroAt (chi q) P.adj I (x := 10) (by simp [Three.adj,Three.keys])
  have z := true_signal hq line slots apartIH P.adj
  erw [rows.left,Finset.sum_insert off,Finset.sum_insert rows.p10,three_sum P proper] at z
  simp only [ten,a,b,mul_zero,zero_add] at z
  exact z

/-- Two matched products of complex focus values. -/
@[expose] def facePair (u : Key → ℂ) (P R : Three) (I H : Suit) :=
  focus u P.adj I P.c * focus u R.neg H (-P.c) +
  focus u P.adj I 1 * focus u R.neg H (-1)

theorem holds (hq : IsPrimitiveRoot q 22) (line : Lines q X Y h w)
    (rows : Rows X P R) (slots : Fields Y I H) (good : H.Proper)
    (hit : facePair (chi q) P R I H = 0) (pivot : (axis (chi q) R.neg H).a ≠ 0) :
    focus (chi q) P.adj I P.c * (component h false P.c + component h true P.c) +
      focus (chi q) P.adj I 1 * component h true 1 = 0 := by
  let u := chi q
  let z := pack H (lane q h)
  let d := focus u P.adj I P.c
  let e := focus u P.adj I 1
  let v := fun y => d * ray u (-P.c) y + e * ray u (-1) y
  have pair : dot H (axis u R.neg H) v = 0 :=
    (dual_dot H _ (ray u (-P.c)) (ray u (-1)) d e).trans hit
  have rel : dot H (axis u R.neg H) v * z.a = dot H z v * (axis u R.neg H).a :=
    laplace H z v (ray u (-R.a)) (ray u (-R.b)) (ray u (-R.c))
      (missing hq line rows slots good (x := R.a) (by simp [Three.keys]))
      (missing hq line rows slots good (x := R.b) (by simp [Three.keys]))
      (missing hq line rows slots good (x := R.c) (by simp [Three.keys]))
  rw [pair,zero_mul] at rel
  have zero := (mul_eq_zero.mp rel.symm).resolve_right pivot
  have gap : 1 ∈ layer Xᶜ false := by
    rw [rows.right]
    exact Finset.mem_insert_self (1 : Key) _
  have a : d * (11*(component h false P.c + component h true P.c)) +
      e * (11*(component h false 1 + component h true 1)) = 0 := by
    change dot H (pack H (lane q h))
      (fun y => d * ray (chi q) (-P.c) y + e * ray (chi q) (-1) y) = 0 at zero
    rwa [dual_dot,inverse_lane hq line slots good,inverse_lane hq line slots good] at zero
  rw [no_at line gap,zero_add] at a
  have z' : (11:ℂ) * (d * (component h false P.c + component h true P.c) +
      e * component h true 1) = 0 := by
    calc
      _ = d * (11*(component h false P.c + component h true P.c)) +
        e * (11*component h true 1) := by ring
      _ = _ := a
  have nz : (11:ℂ) ≠ 0 := by norm_num
  exact (mul_eq_zero.mp z').resolve_left nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Tern
end
