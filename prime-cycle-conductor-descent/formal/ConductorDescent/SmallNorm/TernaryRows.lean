module

public import ConductorDescent.SmallNorm.PuncturedCycles
import ConductorDescent.SmallNorm.SplitFourteen
import ConductorDescent.SmallNorm.EightArrays
import ConductorDescent.Interval.ShortLengths
import ConductorDescent.Interval.PowerImages

/-!
# The six signed inventories at order eleven

For a negative row remove the mark from its cycle. A positive
row without the letter 1 requires two separate punctured cycles,
each of length at least five before removing its mark. This leaves
room for just one triangle.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Fintype G] {A : G → ℂ} {k q : ℕ} {X : Multiset ℂ} {z : ℂ}

/-- The possible multisets of entries before taking powers. -/
inductive Shape (k : ℕ) (X : Multiset ℂ) : Prop
  | triangles {a b c : ℂ} (ha : a ∈ roots k) (hb : b ∈ roots k) (hc : c ∈ roots k)
      (eq : X = puncture 3 1 + (cycleBag 3 a + (cycleBag 3 b + cycleBag 3 c)))
  | fifth {a : ℂ} (fd : 5 ∣ k) (sd : 7 ∣ k) (ha : a ∈ roots k)
      (eq : X = puncture 5 1 + cycleBag 7 a)
  | seventh {a : ℂ} (fd : 5 ∣ k) (sd : 7 ∣ k) (ha : a ∈ roots k)
      (eq : X = puncture 7 1 + cycleBag 5 a)
  | mixed {a b : ℂ} (sd : 7 ∣ k) (ha : a ∈ roots k) (hb : b ∈ roots k)
      (eq : X = 1 ::ₘ (cycleBag 3 a + cycleBag 7 b))
  | pentagons {a b : ℂ} (fd : 5 ∣ k) (ha : a ∈ roots k) (hb : b ∈ roots k)
      (eq : X = 1 ::ₘ (cycleBag 5 a + cycleBag 5 b))
  | exceptional {a : ℂ} (fd : 5 ∣ k) (ha : a ∈ roots k)
      (eq : X = puncture 5 (root 3) + (puncture 5 (root 3 ^ 2) + cycleBag 3 a))

private theorem through (hk : 0 < k) (nz : z ≠ 0) (split : Cycles k (z ::ₘ X)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ k ∧ ∃ Y, Cycles k Y ∧ X = puncture q z + Y := by
  generalize eq : z ::ₘ X = V at split
  induction split generalizing X with
  | nil => simp at eq
  | @cons q a qp qd ha Y rest ih =>
    have hit : z ∈ cycleBag q a + Y := by rw [← eq]; simp
    rcases Multiset.mem_add.mp hit with h | h
    · have change := Eight.cycle_by_power qp (letter_ne_zero hk.ne' ha) nz
        (cycle_power qp h).symm
      rw [change, ← recover_puncture qp, Multiset.cons_add, Multiset.cons_inj_right] at eq
      exact ⟨q, qp, qd, Y, rest, eq⟩
    obtain ⟨W, rfl⟩ := Multiset.exists_cons_of_mem h
    obtain ⟨r, rp, rd, T, tail, form⟩ := ih (X := W) rfl
    rw [Multiset.add_cons, Multiset.cons_inj_right] at eq
    exact ⟨r, rp, rd, _, .cons q a qp qd ha tail, by rw [eq, form, add_left_comm]⟩

private theorem negative (ho : Odd k) (least : 3 = k.minFac) (len : X.card = 11)
    (legal : AllLetters k X) (sum : X.sum = -1) : Shape k X := by
  have letters : AllLetters k (1 ::ₘ X) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hx
    · exact one_pow _
    exact legal z hx
  have split := short_zero_cycles ho least _ letters (by rw [Multiset.card_cons, len])
    (by rw [Multiset.sum_cons, sum, add_neg_cancel])
  obtain ⟨r, rp, rd, Y, rest, form⟩ := through ho.pos one_ne_zero split
  rw [form, Multiset.card_add, puncture_card rp] at len
  have low := odd_ge_three rp (ho.of_dvd_nat rd)
  obtain ⟨i, hi⟩ := ho.of_dvd_nat rd
  have odd : Odd Y.card := ⟨5 - i, by omega⟩
  by_cases three : r = 3
  · rw [three] at form
    have next (p : ℕ) (pp : p.Prime) (pd : p ∣ k) (ne : p ≠ 3) : Y.card < 3 * p := by
      have := odd_ge_three pp (ho.of_dvd_nat pd)
      omega
    rcases odd_partition ho least (by decide) rest odd (by omega) next with
      ⟨prime, _⟩ | ⟨p, q, _, _, lo, le, n, _, a, ha, T, ⟨_, _, b, hb, c, hc, e⟩, f⟩
    · exact ((by decide : ¬ Nat.Prime 9) ((show Y.card = 9 by omega) ▸ prime)).elim
    obtain rfl : p = 3 := by omega
    obtain rfl : q = 3 := by omega
    exact .triangles ha hb hc (by rw [form, f, e])
  obtain ⟨pp, pd, a, ha, eq⟩ := Interval.one_of_odd ho least rest odd (by omega)
  have := odd_ge_three pp odd
  have noNine : r ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ rp)
  rcases (show (r = 5 ∧ Y.card = 7) ∨ (r = 7 ∧ Y.card = 5) by omega) with
    ⟨rfl, n⟩ | ⟨rfl, n⟩
  · rw [n] at pd eq
    exact .fifth rd pd ha (by rw [form, eq])
  rw [n] at pd eq
  exact .seventh pd rd ha (by rw [form, eq])

private theorem singleton (ho : Odd k) (least : 3 = k.minFac) (len : X.card = 11)
    (legal : AllLetters k X) (sum : X.sum = 1) (mem : 1 ∈ X) : Shape k X := by
  obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem mem
  rw [Multiset.card_cons] at len
  rw [Multiset.sum_cons] at sum
  have zero : Y.sum = 0 := add_left_cancel (sum.trans (add_zero _).symm)
  have letters : AllLetters k Y := fun z hz => legal z (Multiset.mem_cons_of_mem hz)
  have split := short_zero_cycles ho least _ letters (by omega) zero
  obtain ⟨p, q, _, _, lo, le, n, pd, qd, a, ha, b, hb, form⟩ :=
    sorted_two ho least split (by omega) ⟨5, by omega⟩ (by omega)
  obtain ⟨i, hi⟩ := ho.of_dvd_nat pd
  rcases (show (p = 3 ∧ q = 7) ∨ (p = 5 ∧ q = 5) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .mixed qd ha hb (by rw [form])
  exact .pentagons pd ha hb (by rw [form])

private theorem apart (hz : z ^ 3 = 1) (ne : z ≠ 1) (miss : 1 ∉ puncture q z) : q ≠ 3 := by
  rintro rfl
  have nz : z ≠ 0 := letter_ne_zero (by decide : 3 ≠ 0) hz
  exact miss ((Multiset.mem_erase_of_ne ne.symm).mpr
    (cycle_mem (by decide) nz ((one_pow _).trans hz.symm)))

private theorem exceptional (ho : Odd k) (least : 3 = k.minFac) (len : X.card = 11)
    (legal : AllLetters k X) (sum : X.sum = 1) (miss : 1 ∉ X) : Shape k X := by
  let w := root 3
  have h : IsPrimitiveRoot w 3 := root_primitive _ (by decide)
  have nz := h.ne_zero (by decide)
  have ne := h.ne_one (by decide)
  have ne' : w ^ 2 ≠ 1 := fun eq => (by decide : ¬ 3 ∣ 2) (h.dvd_of_pow_eq_one _ eq)
  have three : 3 ∣ k := least.symm ▸ Nat.minFac_dvd k
  have first : w ∈ roots k := letter_of_dvd three h.pow_eq_one
  have letters : AllLetters k (w ::ₘ w ^ 2 ::ₘ X) := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact first
    rcases Multiset.mem_cons.mp hz with rfl | hz
    · exact letter_pow first
    exact legal _ hz
  have zero : (w ::ₘ w ^ 2 ::ₘ X).sum = 0 := by
    have hz := h.geom_sum_eq_zero (by decide)
    rw [← Fin.sum_univ_eq_sum_range, Fin.sum_univ_three] at hz
    norm_num at hz
    rw [Multiset.sum_cons, Multiset.sum_cons, sum]
    linear_combination hz
  have split := split_fourteen ho three letters zero
    (by simp only [Multiset.card_cons, len]; decide)
    (by simp only [Multiset.card_cons, len]; omega)
  obtain ⟨p, pp, pd, W, rest, eq⟩ := through ho.pos nz split
  have away : p ≠ 3 := apart h.pow_eq_one ne fun hit => by
    have mem : 1 ∈ w ^ 2 ::ₘ X := by rw [eq]; exact Multiset.mem_add.mpr (.inl hit)
    exact miss ((Multiset.mem_cons.mp mem).resolve_left ne'.symm)
  have hit : w ^ 2 ∈ puncture p w + W := by rw [← eq]; simp
  have inside : w ^ 2 ∈ W := by
    apply (Multiset.mem_add.mp hit).resolve_left
    intro member
    have same := Interval.equal_powers ((Nat.coprime_primes pp (by decide)).mpr away)
      pp.pos (cycle_power pp (Multiset.mem_of_mem_erase member))
      (by rw [pow_right_comm w 2, h.pow_eq_one, one_pow])
    exact (by decide : (2 : ℕ) ≠ 1) (h.pow_inj (by decide) (by decide) (by rwa [pow_one]))
  obtain ⟨Z, rfl⟩ := Multiset.exists_cons_of_mem inside
  rw [Multiset.add_cons, Multiset.cons_inj_right] at eq
  obtain ⟨q, qp, qd, Y, tail, form⟩ := through ho.pos (pow_ne_zero 2 nz) rest
  have away' : q ≠ 3 := apart (letter_pow (j := 2) h.pow_eq_one) ne' fun hq => by
    apply miss
    rw [eq, form]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hq)))
  rw [eq, form, Multiset.card_add, Multiset.card_add, puncture_card pp, puncture_card qp] at len
  have := odd_ge_three pp (ho.of_dvd_nat pd)
  have := odd_ge_three qp (ho.of_dvd_nat qd)
  obtain ⟨i, hi⟩ := ho.of_dvd_nat pd
  obtain ⟨j, hj⟩ := ho.of_dvd_nat qd
  have odd : Odd Y.card := ⟨5 - (i + j), by omega⟩
  obtain ⟨rp, _, a, ha, block⟩ := Interval.one_of_odd ho least tail odd (by omega)
  have := odd_ge_three rp odd
  obtain rfl : p = 5 := by omega
  obtain rfl : q = 5 := by omega
  rw [show Y.card = 3 by omega] at block
  exact .exceptional pd ha (by rw [eq, form, block])

theorem shape (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 11)
    (row : IsRow k A) (sign : rowSum A = -1 ∨ rowSum A = 1) : Shape k (rowBag A) := by
  have len := (card_rowBag A).trans size
  have legal := letters_rowBag _ row
  rcases sign with h | h
  · exact negative ho least len legal h
  by_cases present : 1 ∈ rowBag A
  · exact singleton ho least len legal h present
  exact exceptional ho least len legal h present

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
