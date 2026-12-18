module

public import ConductorDescent.Interval.Small.ShortFives
import ConductorDescent.SmallNorm.SplitFifteen
import ConductorDescent.SmallNorm.Forty
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Test
import ConductorDescent.Interval.StrictRatios

/-!
# The two possible cycle lists at seven sites
-/

public section

namespace ConductorDescent.Interval.Small.Septet

open Boundary SmallNorm Finset Strict Time Further.Range
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- With signs fixed, a row is an adjusted pair of short cycles. -/
@[expose]
def Row (k : ℕ) (A : G → ℂ) : Prop := Double k 3 3 A ∨ Double k 3 5 A

theorem row (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 7)
    (legal : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) : Row k A := by
  obtain ⟨q, r, h⟩ := double_of_bound ko least (by decide) (by omega) (by omega)
    (by omega) (by rw [n]; decide) legal sign
  have := h.lower least
  have := h.sorted
  have := h.total
  have ne : q ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ h.left)
  obtain rfl : q = 3 := by omega
  rcases (show r = 3 ∨ r = 5 by omega) with rfl | rfl
  · exact .inl h
  exact .inr h

theorem Row.fifteen (h : Row k A) : Cover 15 2 1 (rowBag A) := by
  rcases h with h | h <;> exact h.cover (by decide) (by decide)

/-- A divisor q of k and four cycles of lengths 3, 3, 10 − q and q.
Here q is used at 5 or 7. -/
@[expose]
def Lag (k q : ℕ) (X : Multiset ℂ) : Prop :=
  q ∣ k ∧ ∃ a ∈ roots k, ∃ b ∈ roots k, ∃ c ∈ roots k, ∃ d ∈ roots k,
    X = cycleBag 3 a + cycleBag 3 b + (cycleBag (10 - q) c + cycleBag q d)

private theorem collect (h : Packing k X L) (ok : ∀ q ∈ L, q = 3 ∨ q = 5 ∨ q = 7) :
    ∃ R S T, X = R + (S + T) ∧ Uniform k 3 R ∧ Uniform k 5 S ∧ Uniform k 7 T := by
  induction h with
  | nil => exact ⟨0, 0, 0, by simp, .nil, .nil, .nil⟩
  | @cons q a X L qp dv ha _ ih =>
    obtain ⟨R, S, T, eq, x, y, z⟩ := ih (fun r hr => ok r (List.mem_cons_of_mem _ hr))
    rcases ok q List.mem_cons_self with rfl | rfl | rfl
    · exact ⟨cycleBag 3 a + R, S, T, by rw [eq, add_assoc],
        .cons (P := (· = 3)) 3 a qp dv ha rfl x, y, z⟩
    · exact ⟨R, cycleBag 5 a + S, T, by rw [eq]; ac_rfl, x,
        .cons (P := (· = 5)) 5 a qp dv ha rfl y, z⟩
    exact ⟨R, S, cycleBag 7 a + T, by rw [eq]; ac_rfl, x, y,
        .cons (P := (· = 7)) 7 a qp dv ha rfl z⟩

private theorem present (h : Uniform k q X) (pos : 0 < X.card) : q ∣ k := by
  cases h with
  | nil => simp at pos
  | cons r a _ rd _ eq _ => exact eq ▸ rd

private theorem shape (h : Packing k X L) (size : X.card = 16)
    (ok : ∀ q ∈ L, q = 3 ∨ q = 5 ∨ q = 7) : Lag k 5 X ∨ Lag k 7 X := by
  obtain ⟨R, S, T, eq, left, mid, right⟩ := collect h ok
  obtain ⟨i, l, f, hf, fi⟩ := multipliers left
  obtain ⟨j, s, g, hg, gj⟩ := multipliers mid
  obtain ⟨v, u, a, ha, av⟩ := multipliers right
  rw [eq, Multiset.card_add, Multiset.card_add] at size
  have vv : v ≤ 2 := by omega
  have jj : j ≤ 3 := by omega
  have forms : (i = 2 ∧ j = 2 ∧ v = 0) ∨ (i = 3 ∧ j = 0 ∧ v = 1) := by
    interval_cases v <;> interval_cases j <;> omega
  rcases forms with
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · refine .inl ⟨present mid (by omega), f 0, hf 0, f 1, hf 1, g 0, hg 0, g 1, hg 1, ?_⟩
    rw [eq, Multiset.card_eq_zero.mp (show T.card = 0 by omega), add_zero, fi, gj,
      Fin.sum_univ_two, Fin.sum_univ_two]
  refine .inr ⟨present right (by omega), f 0, hf 0, f 1, hf 1, f 2, hf 2, a 0, ha 0, ?_⟩
  rw [eq, Multiset.card_eq_zero.mp (show S.card = 0 by omega), zero_add, fi, av,
    Fin.sum_univ_three, Fin.sum_univ_one, add_assoc (cycleBag 3 (f 0) + _)]

variable [Group G]

theorem lag (ko : Odd k) (least : 3 = k.minFac) (n : Fintype.card G = 7)
    (pair : (A, B) ∈ legendrePairs k G) (l : Row k A) (r : Row k B) (ne : t ≠ 1) :
    Lag k 5 (rowBag (correctedList A B t)) ∨ Lag k 7 (rowBag (correctedList A B t)) := by
  have len : (rowBag (correctedList A B t)).card = 16 := by rw [corrected_length, n]
  have legal := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have cy := split_sixteen ko (least.symm ▸ Nat.minFac_dvd k) (letters_rowBag _ legal)
    (corrected_zero pair ne) len.le (by
      intro a _ h
      rw [h, exceptional_card] at len
      omega) (fun _ => repeated_correction A B t)
  have bound : Cover 15 5 4 (rowBag (correctedList A B t)) :=
    l.fifteen.corrected r.fifteen ko.pos.ne' pair.1 pair.2.1 t
  obtain ⟨L, pack⟩ := lengths cy
  refine shape pack len ?_
  intro x hx
  obtain ⟨xp, xd, _⟩ := pack.part hx
  have low : 3 ≤ x := least.trans_le (Nat.minFac_le_of_dvd xp.two_le xd)
  have small : x ≤ 9 := by
    rcases bound.limit ko.pos.ne' pack hx with dv | le
    · rcases xp.dvd_mul.mp (show x ∣ 3 * 5 from dv) with d | d <;>
        have := Nat.le_of_dvd (by decide) d <;> omega
    exact le
  interval_cases x <;> revert xp <;> decide

end ConductorDescent.Interval.Small.Septet
