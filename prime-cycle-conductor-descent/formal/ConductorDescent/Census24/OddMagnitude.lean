module

public import ConductorDescent.Census24.OddTrial
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# At most four nonzero labels up to sign

Use the smaller of the two residues as a representative.
A represented magnitude takes up at least two slots.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- The integer representative of a label up to sign. -/
@[expose]
def mag (a : ZMod q) := min a.val (-a).val

/-- The nonzero magnitudes of a slot list. -/
@[expose]
def support (zs : Slots q) := ((zs.map mag).toFinset).erase 0

theorem mag_neg (a : ZMod q) : mag (-a) = mag a := by simp [mag, min_comm]

theorem mag_choice (a : ZMod q) : mag a = a.val ∨ mag a = (-a).val :=
  (le_total a.val (-a).val).imp min_eq_left min_eq_right

theorem mem_support {zs : Slots q} {n : ℕ} :
    n ∈ support zs ↔ n ≠ 0 ∧ ∃ a ∈ zs, mag a = n := by
  simp only [support, mem_erase, List.mem_toFinset, List.mem_map]

theorem mag_pos {a : ZMod q} (h : a ≠ 0) : 0 < mag a := by
  have hx : a.val ≠ 0 := mt (ZMod.val_eq_zero _).mp h
  have hy : (-a).val ≠ 0 := mt (ZMod.val_eq_zero _).mp (neg_ne_zero.mpr h)
  unfold mag
  omega

theorem mag_bound [NeZero q] (a : ZMod q) : mag a ≤ q/2 := by
  by_cases ha : a = 0
  · simp [ha, mag]
  have : NeZero a := ⟨ha⟩
  rw [mag, ZMod.val_neg_of_ne_zero]
  omega

theorem distinct_opposites [Fact q.Prime] (hn : 2 < q) {a : ZMod q} (ha : a ≠ 0) :
    a ≠ -a := by
  have ht : (2 : ZMod q) ≠ 0 := by
    rw [← Nat.cast_ofNat (R := ZMod q) (n := 2), Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hn.not_ge (Nat.le_of_dvd (by decide) h)
  intro he
  have hm : 2*a = 0 := by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he
  exact mul_ne_zero ht ha hm

private theorem count_le (zs : Slots q) {a : ZMod q} (ha : a ≠ -a) :
    zs.count a + zs.count (-a) ≤ (zs.map mag).count (mag a) := by
  induction zs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : x = a
    · subst x
      simp only [List.map_cons, List.count_cons, beq_iff_eq, ha, ite_false, ite_true]
      omega
    by_cases hy : x = -a
    · subst x
      simp only [List.map_cons, List.count_cons, beq_iff_eq, hx, ite_false, ite_true, mag_neg]
      omega
    simp only [List.map_cons, List.count_cons, beq_iff_eq, hx, hy, ite_false, add_zero]
    omega

theorem twice [Fact q.Prime] (hn : 2 < q) {zs : Slots q} (h : Paired zs)
    {n : ℕ} (hm : n ∈ support zs) : 2 ≤ (zs.map mag).count n := by
  obtain ⟨hx,a,ha,rfl⟩ := mem_support.mp hm
  have hh : a ≠ 0 := fun he => hx (by simp [he, mag])
  have h₁ := h a hh
  have h₂ := count_le zs (distinct_opposites hn hh)
  have h₃ := List.count_pos_iff.mpr ha
  omega

theorem Trial.bound [Fact q.Prime] (hn : 2 < q) {xs ys : Slots q} (h : Trial xs ys) :
    (support (xs ++ ys)).card ≤ 4 := by
  let zs := xs ++ ys
  have he := calc
    (support zs).card * 2 = ∑ _a ∈ support zs, 2 := by simp
    _ ≤ ∑ a ∈ support zs, (zs.map mag).count a :=
      sum_le_sum fun _ ha => twice hn h.paired ha
    _ ≤ ∑ a ∈ (zs.map mag).toFinset, (zs.map mag).count a :=
      sum_le_sum_of_subset (erase_subset _ _)
    _ = 8 := by rw [List.sum_toFinset_count_eq_length, List.length_map, List.length_append,
                   h.length.1, h.length.2]
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr he

end ConductorDescent.Census24.OddLabels
