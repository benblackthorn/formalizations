module

public import ConductorDescent.SmallNorm.PuncturedCycles
public import ConductorDescent.SmallNorm.CycleLengths
import ConductorDescent.SmallNorm.FiveSeven
import ConductorDescent.SmallNorm.EightArrays

/-!
# The signed rows of order ten

Separate the punctured eleven-cycle from the three remaining forms.
Each of the latter consists of one fixed part and some full triangles
or pentagons whose phases are not yet specified.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {k q : ℕ} {A B : G → ℂ} {X : Multiset ℂ}

/-- A row already on the desired alphabet. -/
@[expose]
def ElevenRow (k : ℕ) (X : Multiset ℂ) : Prop := 11 ∣ k ∧ X = puncture 11 1

/-- The possibilities built with triangles and pentagons. -/
inductive ShortRow (k : ℕ) (X : Multiset ℂ) : Prop
  | positive {Y : Multiset ℂ} (cycles : Three k 3 3 3 Y) (eq : X = 1 ::ₘ Y)
  | third {Y : Multiset ℂ} (cycles : Two k 3 5 Y) (eq : X = puncture 3 1 + Y)
  | fifth {Y : Multiset ℂ} (dv : 5 ∣ k) (cycles : Two k 3 3 Y) (eq : X = puncture 5 1 + Y)

private theorem positive (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (sum : rowSum A = 1) :
    ShortRow k (rowBag A) := by
  obtain ⟨Y, eq⟩ := Multiset.exists_cons_of_mem (positive_has_one ho least size pair sum)
  have len : Y.card = 9 := by
    have h := card_rowBag A
    rw [eq, Multiset.card_cons] at h
    omega
  have zero : Y.sum = 0 := by
    change (rowBag A).sum = 1 at sum
    rw [eq, Multiset.sum_cons] at sum
    exact add_left_cancel (sum.trans (add_zero _).symm)
  have legal : AllLetters k Y := by
    intro z hz
    exact letters_rowBag _ pair.1 z (by rw [eq]; exact Multiset.mem_cons_of_mem hz)
  have split := short_zero_cycles ho least Y legal (by omega) zero
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) : Y.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  rcases odd_partition ho least (by decide) split (by rw [len]; decide) (by omega) next with
    ⟨bad, _⟩ | ⟨r, s, _, _, lo, le, count, form⟩
  · exact ((by decide : ¬Nat.Prime 9) (len ▸ bad)).elim
  obtain rfl : r = 3 := by omega
  obtain rfl : s = 3 := by omega
  exact .positive form eq

private theorem recenter {a : ℂ} (hk : 0 < k) (ha : a ∈ roots k) (qp : q.Prime)
    (hit : 1 ∈ cycleBag q a) : cycleBag q a = 1 ::ₘ puncture q 1 :=
  (Eight.cycle_by_power qp (letter_ne_zero hk.ne' ha) one_ne_zero (cycle_power qp hit).symm).trans
    (recover_puncture qp 1).symm

private theorem negative (ho : Odd k) (least : 3 = k.minFac) (len : X.card = 10)
    (legal : AllLetters k X) (sum : X.sum = -1) : ElevenRow k X ∨ ShortRow k X := by
  have size : (1 ::ₘ X).card = 11 := by rw [Multiset.card_cons, len]
  have letters : AllLetters k (1 ::ₘ X) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hx
    · exact one_pow _
    exact legal _ hx
  have split := short_zero_cycles ho least _ letters (by omega) (by rw [Multiset.sum_cons, sum,
    add_neg_cancel])
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) :
      (1 ::ₘ X).card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  rcases odd_partition ho least (by decide) split (by rw [size]; decide) (by omega) next with
    ⟨_, dv, a, ha, eq⟩ | ⟨r, s, rp, _, lo, le, count, form⟩
  · rw [size] at dv eq
    have hit : 1 ∈ cycleBag 11 a := eq ▸ Multiset.mem_cons_self _ _
    exact .inl ⟨dv, (Multiset.cons_inj_right _).mp (eq.trans (recenter ho.pos ha (by decide) hit))⟩
  have four : r ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) rp
  obtain rfl : r = 3 := by omega
  obtain rfl : s = 5 := by omega
  obtain ⟨pd, a, ha, Y, ⟨_, qd, b, hb, c, hc, rfl⟩, eq⟩ := form
  have hit : 1 ∈ cycleBag 3 a + (cycleBag 3 b + cycleBag 5 c) :=
    eq ▸ Multiset.mem_cons_self _ _
  right
  rcases Multiset.mem_add.mp hit with h | h
  · rw [recenter ho.pos ha (by decide) h, Multiset.cons_add, Multiset.cons_inj_right] at eq
    exact .third ⟨pd, qd, b, hb, c, hc, rfl⟩ eq
  rcases Multiset.mem_add.mp h with h | h
  · rw [add_left_comm, recenter ho.pos hb (by decide) h, Multiset.cons_add,
      Multiset.cons_inj_right] at eq
    exact .third ⟨pd, qd, a, ha, c, hc, rfl⟩ eq
  rw [← add_assoc, add_comm _ (cycleBag 5 c), recenter ho.pos hc (by decide) h,
    Multiset.cons_add, Multiset.cons_inj_right] at eq
  exact .fifth qd ⟨pd, pd, a, ha, b, hb, rfl⟩ eq

theorem signed_row (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (sum : rowSum A = -1 ∨ rowSum A = 1) :
    ElevenRow k (rowBag A) ∨ ShortRow k (rowBag A) := by
  rcases sum with neg | pos
  · exact negative ho least ((card_rowBag _).trans size) (letters_rowBag _ pair.1) neg
  exact .inr (positive ho least size pair pos)

omit [Group G] in
theorem ElevenRow.result (row : ElevenRow k (rowBag A)) :
    11 ∣ k ∧ IsRow 11 A ∧ rowSum A = -1 := by
  have eq := row.2
  have full : 1 ::ₘ rowBag A = cycleBag 11 1 := by rw [eq, recover_puncture (by decide)]
  refine ⟨row.1, fun i => ?_, ?_⟩
  · have hit : A i ∈ cycleBag 11 1 := by
      rw [← full]
      exact Multiset.mem_cons_of_mem (Multiset.mem_map_of_mem A (Finset.mem_univ_val _))
    exact (cycle_power (by decide : Nat.Prime 11) hit).trans (one_pow _)
  have zero := cycle_sum (by decide : Nat.Prime 11) (1 : ℂ)
  rw [← full, Multiset.sum_cons] at zero
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

end ConductorDescent.SmallNorm.Time.Ten
