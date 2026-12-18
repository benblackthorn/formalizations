module

public import ConductorDescent.Interval.Small.Cancellation
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# A difference of agreement counts that cancels pentagons
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {a b c d z : ℂ}

theorem positive_energy (hk : 0 < k) (n : Fintype.card G = 11) (h : Double k 5 5 A) :
    5 * links 7 1 (rowBag A) (rowBag A) = links 35 1 (rowBag A) (rowBag A) + 4 := by
  obtain ⟨a, ha, b, hb, eq⟩ := h.plus (by omega)
  have same := both_cancel hk (by decide : Nat.Prime 5) (by decide : Nat.Coprime 5 7) ha hb eq
  norm_num at same
  omega

theorem negative_energy (hk : 0 < k) (n : Fintype.card G = 11) (h : Double k 5 7 A) :
    5 * links 7 1 (rowBag A) (rowBag A) ≤ links 35 1 (rowBag A) (rowBag A) + 214 := by
  obtain ⟨_, _, a, ha, b, hb, eq⟩ := (h.minus (by omega)).2
  rw [Assembly.completed, ← Multiset.singleton_add] at eq
  have seven (m : ℕ) (dv : 7 ∣ m) : links m 1 (cycleBag 7 b) (cycleBag 7 b) = 49 := by
    rw [links_block (full_block (by decide) (letter_ne_zero hk.ne' hb)) dv,
      card_cycleBag, div_one, count_full (by decide) dv, ite_eq_left rfl]
  have gap := without_cycle hk (by decide : Nat.Prime 5)
    (by decide : Nat.Coprime 5 7) ha (cycleBag 7 b)
  rw [show 7 * 5 = 35 from rfl] at gap
  rw [seven 35 (by decide), seven 7 (by decide), ← eq, add_unit_links, add_unit_links] at gap
  have bound := powerCount_le 35 1 (rowBag A)
  rw [card_rowBag, n] at bound
  omega

end ConductorDescent.Interval.Small
