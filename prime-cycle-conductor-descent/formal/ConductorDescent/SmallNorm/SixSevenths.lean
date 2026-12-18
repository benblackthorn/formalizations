module

public import ConductorDescent.SmallNorm.SixLags
public import ConductorDescent.SmallNorm.SevenRows
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.SmallNorm.PowerPartition
import ConductorDescent.SmallNorm.Projection
import ConductorDescent.Interval.TriangleLists
import ConductorDescent.Interval.ListCycles
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Order six and sums of seventh roots

The projected companion has squared modulus nine. The projected
corrected lists have sums zero or fourteen, since a decomposition
into two heptagons puts one correction in each. Their total would
have to be seven.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval Finset

universe u

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G]
  {A B : G → ℂ} {X D : Multiset ℂ}

theorem power_total [DecidableEq G] (hk : 0 < k) (left : IsRow k A) (right : IsRow k B)
    (q : ℕ) :
    let U := ((rowBag A).map (· ^ q)).sum
    let V := ((rowBag B).map (· ^ q)).sum
    (∑ t ∈ univ.erase 1, ((rowBag (correctedList A B t)).map (· ^ q)).sum) =
      U * star U + V * star V - 2 := by
  dsimp only
  rw [projected_identity hk left right, row_power, row_power,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_ofNat, Complex.star_def,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]

theorem Two.triangles (h : Two k 3 3 X) (cop : q.Coprime 3) :
    (X.map (· ^ q)).sum = 0 := by
  obtain ⟨dv, _, a, ha, b, hb, rfl⟩ := h
  rw [Multiset.map_add, Multiset.sum_add, off_block (by decide) dv ha cop,
    off_block (by decide) dv hb cop, zero_add]

theorem ten_lengths (ho : Odd k) (least : 3 = k.minFac) (cyc : Cycles k X) (len : X.card = 10) :
    Two k 3 7 X ∨ Two k 5 5 X := by
  obtain ⟨r, s, rp, sp, lo, le, sum, form⟩ :=
    sorted_two ho least cyc (by omega) ⟨5, by omega⟩ (by omega)
  have nr : r ≠ 4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ rp)
  rcases (show (r = 3 ∧ s = 7) ∨ (r = 5 ∧ s = 5) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl form
  exact .inr form

omit [Group G] in
private theorem second (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (hB : IsRow k B) {S : Finset (Fin 7)} (sd : 7 ∣ k) (part : SeventhPart S)
    (eq : rowSum B + (seventhBag S).sum = 0) :
    ((rowBag B).map (· ^ 7)).sum = 3 ∨ ((rowBag B).map (· ^ 7)).sum = -3 := by
  have len : (rowBag B + seventhBag S).card = 6 + S.card := by
    rw [Multiset.card_add, card_rowBag, size, seventh_card]
  have legal : AllLetters k (rowBag B + seventhBag S) := by
    intro z hz
    exact (Multiset.mem_add.mp hz).elim (letters_rowBag B hB z) (seventh_letters sd S z)
  have split := short_zero_cycles ho least _ legal
    (by have := part.size; omega) (by rw [Multiset.sum_add]; exact eq)
  have prime := (by decide : Nat.Prime 7)
  have test : ((rowBag B + seventhBag S).map (· ^ 7)).sum = if S.card = 3 then 0 else 7 := by
    rcases part.size with three | four
    · rw [ite_eq_left three]
      exact retained prime split fun Y h t => by
        obtain ⟨i, hi⟩ := h.odd_of_short ho (by omega) (by omega)
        omega
    rw [ite_eq_right (by omega : S.card ≠ 3)]
    have low : 4 ≤ powerCount 7 1 (rowBag B + seventhBag S) := by
      rw [powerCount_add]
      have right : powerCount 7 1 (seventhBag S) = 4 := by
        simp [powerCount, seventh_repeat (dvd_refl 7), four]
      omega
    rcases ten_lengths ho least split (by omega) with
      ⟨td, _, a, ha, b, _, form⟩ | ⟨_, _, a, ha, b, hb, form⟩
    · rw [form, powerCount_add, count_full prime (dvd_refl _) b] at low
      have lim := powerCount_other ho.pos.ne' prime (by decide : Nat.Prime 3) (by decide) 1 ha
      have base : b ^ 7 = 1 := by
        by_contra ne
        rw [ite_eq_right ne] at low
        omega
      rw [form, Multiset.map_add, Multiset.sum_add, off_block (by decide) td ha (by decide),
        collapse prime, base]
      norm_num
    rw [form, powerCount_add] at low
    have := powerCount_other ho.pos.ne' prime (by decide : Nat.Prime 5) (by decide) 1 ha
    have := powerCount_other ho.pos.ne' prime (by decide : Nat.Prime 5) (by decide) 1 hb
    omega
  rw [Multiset.map_add, Multiset.sum_add, seventh_repeat (dvd_refl _),
    Multiset.sum_replicate, nsmul_eq_mul, mul_one] at test
  rcases part.size with h | h
  · right
    norm_num [h] at test
    linear_combination test
  left
  norm_num [h] at test
  linear_combination test

private theorem lag (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (pair : (A, B) ∈ legendrePairs k G) (t : G) (ne : t ≠ 1) :
    let V := ((rowBag (correctedList A B t)).map (· ^ 7)).sum
    V = 0 ∨ V = 14 := by
  have prime := (by decide : Nat.Prime 7)
  rcases fourteen_lengths ho least (six_lags ho least size pair t ne)
      (by rw [corrected_length, size]) with
    ⟨_, _, a, ha, b, hb, form⟩ | ⟨td, ed, a, ha, b, hb, form⟩ |
    ⟨td, a, ha, _, ⟨_, b, hb, _, ⟨_, fd, c, hc, d, hd, eq⟩, rfl⟩, form⟩
  · have corr : 2 ≤ (rowBag (correctedList A B t)).count 1 := by
      have h := corrected_count 1 A B t
      simp only [powerCount, pow_one, Multiset.map_id'] at h
      omega
    rw [form, Multiset.count_add,
      Triangles.cycle_multiplicity prime (letter_ne_zero ho.pos.ne' ha),
      Triangles.cycle_multiplicity prime (letter_ne_zero ho.pos.ne' hb), one_pow] at corr
    split_ifs at corr with ea eb <;> try omega
    right
    rw [form, Multiset.map_add, Multiset.sum_add, collapse prime, collapse prime, ← ea, ← eb]
    norm_num
  · left
    rw [form, Multiset.map_add, Multiset.sum_add,
      off_block (by decide) td ha (by decide), off_block (by decide) ed hb (by decide), add_zero]
  left
  simp only [form, eq, Multiset.map_add, Multiset.sum_add, off_block (by decide) td ha
    (by decide : Nat.Coprime 7 3), off_block (by decide) td hb (by decide : Nat.Coprime 7 3),
    off_block (by decide) td hc (by decide : Nat.Coprime 7 3),
    off_block (by decide) fd hd (by decide : Nat.Coprime 7 5), add_zero]

theorem six_sevenths (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (pair : (A, B) ∈ legendrePairs k G) (first : Two k 3 3 (rowBag A))
    {S : Finset (Fin 7)} (sd : 7 ∣ k) (part : SeventhPart S)
    (eq : rowSum B + (seventhBag S).sum = 0) : False := by
  classical
  let f := fun t => ((rowBag (correctedList A B t)).map (· ^ 7)).sum
  have total : (∑ t ∈ univ.erase 1, f t) = 7 := by
    have h := power_total ho.pos (A := A) (B := B) pair.1 pair.2.1 7
    dsimp only at h
    rw [first.triangles (by decide)] at h
    rcases second ho least size (B := B) pair.2.1 sd part eq with e | e <;>
      rw [e] at h <;> exact h.trans (by norm_num)
  have filter : (∑ t ∈ univ.erase 1, f t) =
      ∑ _t ∈ (univ.erase 1).filter (fun t => f t = 14), (14 : ℂ) := by
    rw [sum_filter]
    refine sum_congr rfl fun t ht => ?_
    rcases lag ho least size pair t (mem_erase.mp ht).1 with h | h
    · simp [f, h]
    simp [f, h]
  rw [filter, sum_const, nsmul_eq_mul] at total
  have impossible (m : ℕ) (h : (m : ℂ) * 14 = 7) : False := by
    have : m * 14 = 7 := by exact_mod_cast h
    omega
  exact impossible _ total

end ConductorDescent.SmallNorm
