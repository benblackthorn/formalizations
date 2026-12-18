module

public import ConductorDescent.Interval.Small.SeptetLabels
public import ConductorDescent.Interval.Small.SeptetPositive
import ConductorDescent.SmallNorm.LagProduct

/-!
# No repeated layer at seven in the heptagon case
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}
variable {a b c d u v w z : ℂ}


private theorem two_trivial (hk : 0 < k) (hd : d ∈ roots k)
    (hit : 5 ≤ powerCount 3 1 X) (tm : 3 ∣ m)
    (eq : X = cycleBag 3 a + cycleBag 3 b + (cycleBag 3 c + cycleBag 7 d))
    (prod : a ^ m * b ^ m * c ^ m = 1) : a ^ m = 1 ∧ b ^ m = 1 ∧ c ^ m = 1 := by
  have small := powerCount_other hk.ne' (by decide : Nat.Prime 3) (by decide : Nat.Prime 7)
    (by decide) 1 hd
  have base {x : ℂ} (h : x ^ 3 = 1) : x ^ m = 1 := by
    obtain ⟨v, rfl⟩ := tm
    rw [pow_mul, h, one_pow]
  rw [eq] at hit
  simp only [powerCount_add, count_full (by decide : Nat.Prime 3) (dvd_refl 3)] at hit
  have two : (a ^ m = 1 ∧ b ^ m = 1) ∨ (a ^ m = 1 ∧ c ^ m = 1) ∨ (b ^ m = 1 ∧ c ^ m = 1) := by
    have raw : (a ^ 3 = 1 ∧ b ^ 3 = 1) ∨ (a ^ 3 = 1 ∧ c ^ 3 = 1) ∨ (b ^ 3 = 1 ∧ c ^ 3 = 1) := by
      split_ifs at hit <;> first | omega | tauto
    exact raw.imp (And.imp base base) (Or.imp (And.imp base base) (And.imp base base))
  rcases two with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩ <;> simp [l,r] at prod ⊢ <;> assumption

theorem high_seven (hk : 0 < k) (dv : 3 ∣ k) (n : Fintype.card G = 7)
    (pair : (A, B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B)
    (h : Pattern k 7 A B) (lay : Layer 7 m A B) (fd : 5 ∣ m) (sd : 7 ∣ m) : False := by
  obtain ⟨aa, bb⟩ := positive hk dv n pair l r h
  obtain ⟨t, ne, hit⟩ := five_hits hk n pair.1 pair.2.1 aa bb
  obtain ⟨_, a, _, b, _, c, _, d, hd, eq⟩ := h t ne
  rw [show 10 - 7 = 3 by decide] at eq
  have prod := three_labels (lag_product hk pair.1 pair.2.1 t) (lay.powers t) eq
  obtain ⟨am, bm, cm⟩ := two_trivial hk hd hit lay.1 eq prod
  have move := lay.moves hk n pair l r (by decide) (by decide) sd fd ne
  rw [eq] at move
  obtain ⟨x, hx, y, hy, nx, ny, diff⟩ := move
  have same (z : ℂ) (hz : z ∈ cycleBag 3 a + cycleBag 3 b + (cycleBag 3 c + cycleBag 7 d))
      (nz : z ^ m ≠ 1) : z ^ m = d ^ m := by
    simp only [Multiset.mem_add] at hz
    rcases hz with (w|w)|(w|w)
    · exact (nz ((constant (by decide) lay.1 w).trans am)).elim
    · exact (nz ((constant (by decide) lay.1 w).trans bm)).elim
    · exact (nz ((constant (by decide) lay.1 w).trans cm)).elim
    exact constant (by decide) sd w
  exact diff ((same x hx nx).trans (same y hy ny).symm)

end ConductorDescent.Interval.Small.Septet
