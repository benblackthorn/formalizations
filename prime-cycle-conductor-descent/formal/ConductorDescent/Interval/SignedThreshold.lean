module

public import ConductorDescent.Interval.SignedRails

/-!
# The number of cells left after deleting equal-length lines

If no fifth line is discarded, one singleton term per remaining cell
exceeds the allowance. If a fifth line is discarded, count two terms
per cell. This gives a strict inequality at both orders.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {X Y : Finset G} {h : ℂ}

theorem Panel.mixed (P : Panel L) : L.p ≠ L.q := by
  by_contra eq
  have one (i : Fin 3) : sizes L.p L.q i = L.q := by fin_cases i <;> simp [sizes,eq]
  exact P.diff ((one _).trans (one _).symm)

theorem line_sizes (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (mix : L.p ≠ L.q) (good : NontrivialRatio h) :
    let D := (lines L R 35 5 h).card
    let E := (lines L R 35 7 h).card
    (Fintype.card G = 16 ∧ L.s + R.s ≤ 1 ∧ D ≤ 3 ∧ E = 0) ∨
    (Fintype.card G = 18 ∧ D ≤ L.s + R.s ∧ E + (L.s + R.s) ≤ 2) := by
  have a := L.shape
  have b := R.shape
  unfold Shape at a b
  have five := line_bound L R hk good 5
  have seven := line_bound L R hk good 7
  dsimp only
  rcases a with ⟨n,p,⟨q,s⟩|⟨q,s⟩⟩|⟨n,⟨p,q,s⟩|⟨p,q,s⟩⟩ <;>
    rcases b with ⟨m,x,⟨y,u⟩|⟨y,u⟩⟩|⟨m,⟨x,y,u⟩|⟨x,y,u⟩⟩ <;>
    first | omega |
      (rw [p,q,x,y] at five seven; norm_num only [ite_true,ite_false] at five seven; omega)

theorem Panel.wide (P : Panel L) :
    4 ≤ (L.block P.i).card ∧ 6 ≤ (L.block P.j).card ∧
      11 + L.s ≤ (L.block P.i).card + (L.block P.j).card ∧
      4 + L.s ≤ (L.block P.i).card ∧ 6 + L.s ≤ (L.block P.j).card := by
  have x := L.broad P.i
  have y := L.broad P.j
  have z := L.pair_size P.ne
  rw [P.five] at x
  rw [P.seven] at y
  rw [P.five,P.seven] at z
  omega

theorem Panel.excess (P : Panel L) (R : Layout k B) (hk : 0 < k)
    (good : NontrivialRatio P.step)
    (x : (L.block P.i).card ≤ X.card + (lines L R 35 7 P.step).card)
    (y : (L.block P.j).card ≤ Y.card + (lines L R 35 5 P.step).card) :
    (Fintype.card G - 1) * (L.s + R.s) <
      (if (lines L R 35 5 P.step).card = 0 then 1 else 2) * (X.card * Y.card) := by
  obtain ⟨a,b,e,u,v⟩ := P.wide
  have := R.shape.one
  have := L.shape.one
  rcases line_sizes L R hk P.mixed good with ⟨n,lo,first,last⟩ | ⟨n,first,last⟩
  · rw [n]
    have cap := Nat.mul_le_mul_left (16-1) lo
    have w := Nat.mul_le_mul (show 4 ≤ X.card by omega) (show 3 ≤ Y.card by omega)
    split
    · have w := Nat.mul_le_mul (show 4 ≤ X.card by omega) (show 6 ≤ Y.card by omega)
      omega
    omega
  rw [n]
  rcases show L.s + R.s = 0 ∨ L.s + R.s = 1 ∨ L.s + R.s = 2 by omega with w | w | w
  · rw [w]
    have := Nat.mul_le_mul (show 2 ≤ X.card by omega) (show 6 ≤ Y.card by omega)
    split <;> omega
  · rw [w]
    have total : 18 ≤ X.card * Y.card := by
      by_cases lo : 4 ≤ X.card
      · exact (show 18 ≤ 4*5 by decide).trans (Nat.mul_le_mul lo (by omega))
      exact Nat.mul_le_mul (show 3 ≤ X.card by omega) (show 6 ≤ Y.card by omega)
    split <;> omega
  rw [w]
  split
  · have := Nat.mul_le_mul (show 5 ≤ X.card by omega) (show 7 ≤ Y.card by omega)
    omega
  have := Nat.mul_le_mul (show 5 ≤ X.card by omega) (show 5 ≤ Y.card by omega)
  omega

end ConductorDescent.Interval.SignedEven
