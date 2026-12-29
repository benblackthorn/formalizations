module

public import Cyc22FixtureMomentDigits
public import Mathlib.Data.Finset.Card

public section

/- The only finite decisions here concern at most two free keys
at once. No test over original masks or over roots in K. -/
noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Exclusion of both unit endpoints from a single residue. -/
@[expose]
def Apart (n : F) : Prop := n ≠ 1 ∧ n ≠ -1
/-- Requirement that the whole set avoid the unit endpoints. -/
@[expose]
def Outside (N : Finset F) : Prop := ∀ n ∈ N, Apart n

private theorem good2 : ∀ a b : F, a ≠ b → Apart a → Apart b →
    mu 0 a + mu 0 b = 0 → mu 1 a + mu 1 b ≠ 0 ∧ mu 2 a + mu 2 b ≠ 0 := by
  unfold Apart
  decide

private def third (a : F) : Prop := ∀ b c : F,
    a ≠ b → a ≠ c → b ≠ c → Apart a → Apart b → Apart c →
    mu 0 a + (mu 0 b + mu 0 c) = 0 →
    mu 1 a + (mu 1 b + mu 1 c) ≠ 0 ∧ mu 2 a + (mu 2 b + mu 2 c) ≠ 0

private theorem good3 (a : F) : third a := by
  have all : ∀ i : F, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨
      i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by decide
  rcases all a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold third Apart <;> decide

theorem small_keys {N : Finset F} (away : Outside N)
    (size : N.card=2 ∨ N.card=3) (m0 : total 0 N=0) :
    total 1 N ≠ 0 ∧ total 2 N ≠ 0 := by
  rcases size with h|h
  · obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp h
    have t := good2 a b ab (away a (by simp)) (away b (by simp))
    simp [total,ab] at m0 ⊢
    exact t m0
  · obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp h
    have t := good3 a b c ab ac bc
      (away a (by simp)) (away b (by simp)) (away c (by simp))
    simp [total,ab,ac,bc] at m0 ⊢
    exact t m0

private theorem no_three {x y z : F} (xy : x ≠ y)
    (a : h1 x y z = 0) (b : h2 x y z = 0) : False := by
  have h : z= -(x+y) := by
    calc
      _ = h1 x y z - (x+y) := by unfold h1; ring
      _ = _ := by rw [a,zero_sub]
  rw [h] at b
  have eq : x^2+x*y+y^2=0 := by
    calc
      _ = h2 x y (-(x+y)) := by unfold h2 e2; ring
      _ = _ := b
  have small : ∀ u v : F, u^2+u*v+v^2=0 → u=v := by decide
  exact xy (small x y eq)

variable {K : Type} [Field K] [CharZero K] {W : K} {x y z : F}

theorem no_small (hw : IsPrimitiveRoot W 11) (δ : F → ℤ) {N : Finset F}
    (away : Outside N) (size : N.card=2 ∨ N.card=3)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    folded (wave W) δ N x y z ≠ 0 := by
  intro h
  obtain ⟨a,b,c⟩ := necessary_digits hw xy xz yz h
  obtain ⟨b0,c0⟩ := small_keys away size a
  exact no_three xy ((mul_eq_zero.mp b).resolve_right b0)
    ((mul_eq_zero.mp c).resolve_right c0)

theorem pure_three (hw : IsPrimitiveRoot W 11) {t : F} (apart : Apart t)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    cycleSum (wave W) x y z t ≠ 0 := by
  intro h
  have vanish : folded (wave W) (fun _ => 0) {t} x y z = 0 := by
    simp [folded,h]
  have a := (necessary_digits hw xy xz yz vanish).1
  have t0 : ∀ n : F, n ≠ 1 → n ≠ -1 → mu 0 n ≠ 0 := by decide
  have zero : mu 0 t = 0 := by simpa [total] using a
  exact t0 t apart.1 apart.2 zero

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
