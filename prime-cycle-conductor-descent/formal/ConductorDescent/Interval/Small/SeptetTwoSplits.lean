module

import ConductorDescent.Basic.ListIdentities
public import ConductorDescent.Interval.Small.SeptetRatios

/-!
# Both rows split into four and three
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}


/-- Each nonidentity fifth root occurs twelve times among the directed ratios
of mth powers, counting ordered pairs within each row. -/
@[expose]
def Twelve (m : ℕ) (A B : G → ℂ) : Prop :=
  ∀ z : ℂ, z ^ 5 = 1 → z ≠ 1 →
    links m z (rowBag A) (rowBag A) + links m z (rowBag B) (rowBag B) = 12

theorem Twelve.symm (h : Twelve m A B) : Twelve m B A :=
  fun z zp ne => (add_comm ..).trans (h z zp ne)

variable {a b : ℂ}

theorem phase (pow : ∀ x, (A x ^ m) ^ 5 = 1)
    (eq : rowBag A = {1} + (cycleBag 3 a + cycleBag 3 b)) : (a ^ m) ^ 5 = 1 := by
  have mem : a ∈ rowBag A := by
    rw [eq]
    simp [cycle_origin (by decide : Nat.Prime 3)]
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp mem
  exact pow x

private theorem six_five (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (ap : ∀ x, (A x ^ m) ^ 5 = 1) (bp : ∀ x, (B x ^ m) ^ 5 = 1)
    (six : Six k m A) (five : Five m B) (off : Twelve m A B) : False := by
  obtain ⟨a,ha,b,hb,ne,same,eq⟩ := six
  have h := phase ap eq
  have count := off _ h ne
  rw [five.nine n bp h ne, directed_count hk tm ha hb eq
    (pow_ne_zero m (letter_ne_zero hk.ne' ha)) ne, same, ite_eq_left rfl] at count
  omega

private theorem range (hk : 0 < k) (n : Fintype.card G = 7) (tm : 3 ∣ m)
    (pm : ¬5 ∣ m) (pow : ∀ x, (A x ^ m) ^ 5 = 1) (h : Row k A) :
    (score m A = 13 ∧ Five m A) ∨ score m A = 19 ∨
      (score m A = 25 ∧ Split k m A) ∨ (score m A = 37 ∧ Six k m A) ∨ score m A = 49 := by
  rcases h with h|h
  · exact .inr ((positive_shape hk n tm h).imp_left And.left)
  rcases negative_shape hk n tm pm pow h with ⟨x,_,u⟩|⟨x,_⟩
  · exact .inl ⟨x,u⟩
  exact .inr (.inl x)

theorem two_splits (hk : 0 < k) (n : Fintype.card G = 7)
    (l : Row k A) (r : Row k B) (lay : Layer 5 m A B) (pm : ¬5 ∣ m)
    (sum : score m A + score m B = 50) (off : Twelve m A B) :
    Split k m A ∧ Split k m B := by
  have ap := lay.2.1
  have bp := lay.2.2.1
  rcases range hk n lay.1 pm ap l with ⟨x,u⟩|x|⟨x,u⟩|⟨x,u⟩|x <;>
    rcases range hk n lay.1 pm bp r with ⟨y,v⟩|y|⟨y,v⟩|⟨y,v⟩|y <;> try omega
  · exact (six_five hk n lay.1 bp ap v u off.symm).elim
  · exact ⟨u,v⟩
  exact (six_five hk n lay.1 ap bp u v off).elim

end ConductorDescent.Interval.Small.Septet
