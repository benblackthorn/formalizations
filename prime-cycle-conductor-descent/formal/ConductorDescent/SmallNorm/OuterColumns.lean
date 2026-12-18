module

public import ConductorDescent.SmallNorm.HigherColumns
public import ConductorDescent.SmallNorm.MinimalColumns
import ConductorDescent.Interval.Splitting

/-!
# The last prime of a minimal sum

At an additional prime the shortest column uses at most three letters.
If a second column lacks one of them, the shortage bound spends all
but enough for copies of the shortest column. The resulting list has
distinct letters and cannot have length thirty-five.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

variable {r m : ℕ} {X : Multiset ℂ} {F : Fin r → Multiset ℂ} {i j : Fin r}

private theorem mass_one (short : ∀ t, (F i).card ≤ (F t).card) (j : Fin r) :
    (r - 1) * (F i).card + (F j).card ≤ ∑ t, (F t).card := by
  rw [← sum_erase_add _ _ (mem_univ j)]
  have h := sum_le_sum (s := univ.erase j) (f := fun _ => (F i).card) (fun t _ => short t)
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact Nat.add_le_add_right h _

private theorem mass_two (short : ∀ t, (F i).card ≤ (F t).card) (l : Fin r) (ne : l ≠ j) :
    (r - 2) * (F i).card + (F l).card + (F j).card ≤ ∑ t, (F t).card := by
  have mem : l ∈ univ.erase j := mem_erase.mpr ⟨ne, mem_univ _⟩
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add _ _ mem]
  have h := sum_le_sum (s := (univ.erase j).erase l) (f := fun _ => (F i).card)
    (fun t _ => short t)
  rw [sum_const, card_erase_of_mem mem, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin, smul_eq_mul, Nat.sub_sub] at h
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

private theorem except_one (eq : ∀ t, t ≠ j → F t = F i) :
    ∑ t, (F t).card = (r - 1) * (F i).card + (F j).card := by
  rw [← sum_erase_add _ _ (mem_univ j)]
  have h : ∑ t ∈ univ.erase j, (F t).card = ∑ _ ∈ univ.erase j, (F i).card :=
    sum_congr rfl fun t ht => by rw [eq t (mem_erase.mp ht).1]
  rw [h, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]

private theorem inconsistent {s v : ℕ} (rp : r.Prime) (large : 11 ≤ r)
    (size : (s = 1 ∧ v ≤ 30) ∨ (s = 2 ∧ v ≤ 20)) (cost : (5 - s) * 6 ≤ v)
    (length : s = 1 → v = 24 ∨ 28 ≤ v) : (r - 1) * s + v ≠ 35 := by
  rcases size with ⟨one, _⟩ | ⟨two, _⟩
  · have := length one
    have := rp.eq_two_or_odd
    rw [one, mul_one]
    omega
  rw [two]
  omega

private theorem no_deficit {η : ℂ} (rp : r.Prime) (large : 11 ≤ r) (cop : r.Coprime m)
    (hm : FiveAlphabet m) (prim : IsPrimitiveRoot η r) (form : X = columns η F)
    (letters : ∀ t, AllLetters m (F t)) (same : ∀ t u, (F t).sum = (F u).sum)
    (free : ∀ t, ZeroFree (F t)) (size : MinimalWindow X)
    (pos : 0 < (F i).card) (short : ∀ t, (F i).card ≤ (F t).card)
    (j : Fin r) : F i ≤ F j := by
  by_contra miss
  have total := column_weight form
  have mass := mass_one short j
  have low := Nat.mul_le_mul_right (F i).card (show 10 ≤ r - 1 by omega)
  have few := size.1
  have small : (F i).card < 5 := by omega
  have cost := hm.cost (letters i) (letters j) small (same i j) miss
  have limit : DeficitSize (F i) (F j) := by unfold DeficitSize; omega
  have all (t) (ne : t ≠ j) : F t = F i := by
    symm
    apply (free t).exact _ (same i t)
    by_contra absent
    have := mass_two short t ne
    have := hm.cost (letters i) (letters t) small (same i t) absent
    have := Nat.mul_le_mul_right (F i).card (show 9 ≤ r - 2 by omega)
    omega
  obtain ⟨left, right, length⟩ := deficit_shape hm
    ⟨letters i, letters j, same i j, miss, free j⟩ limit
  rcases size.2 with exactSize | repeated
  · exact inconsistent rp large limit cost length
      ((except_one all).symm.trans (total.symm.trans exactSize))
  apply repeated
  apply columns_nodup rp prim cop form letters
  intro t
  by_cases here : t = j
  · rwa [here]
  rwa [all t here]

/-- Nonzero column sums force a common shortest column. -/
theorem parallel (rp : r.Prime) (large : 11 ≤ r) (cop : r.Coprime m) (hm : FiveAlphabet m)
    (form : X = columns (root (r * m) ^ m) F) (letters : ∀ t, AllLetters m (F t))
    (same : ∀ t u, (F t).sum = (F u).sum) (live : ∀ t, (F t).sum ≠ 0)
    (h : MinimalVanish X) (size : MinimalWindow X) : Cycles (r * m) X := by
  have pos := Nat.mul_pos rp.pos hm.pos
  have prim := (root_primitive _ pos.ne').pow pos (Nat.mul_comm r m)
  have free (t : Fin r) := h.column_free form (prim.ne_zero rp.ne_zero) t (live t)
  let : NeZero r := ⟨rp.ne_zero⟩
  obtain ⟨i, _, short⟩ := exists_min_image univ (fun t => (F t).card) univ_nonempty
  have nonempty : 0 < (F i).card := Multiset.card_pos.mpr fun nil =>
    live i (by rw [nil, Multiset.sum_zero])
  have incl := no_deficit rp large cop hm prim form letters same free size nonempty
    (fun t => short t (mem_univ _))
  rw [form]
  apply Interval.assemble_slices rp hm.pos F letters same i incl
  intro t Z le sum
  rw [free t _ le sum]
  exact Cycles.nil

end ConductorDescent.SmallNorm
