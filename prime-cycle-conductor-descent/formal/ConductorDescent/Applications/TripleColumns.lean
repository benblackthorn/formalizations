module

public import ConductorDescent.Applications.TripleTrials
public import ConductorDescent.Applications.OddOrder
public import ConductorDescent.Applications.OddAffine

/-!
# Reading masks from their membership columns

The rank of a mask is its binary membership word. An admissible
representative is centred, has one of the three possible smallest
sizes, and minimizes this rank under every dilation.
-/

public section

namespace ConductorDescent.Triples

open OddCatalog

/-- A mask on the cyclic group of order twenty-nine. -/
abbrev Part := Finset (ZMod 29)

/-- Read a single mask from its twenty-nine columns. -/
@[expose]
def read (C : ℕ → ℕ) (i : ℕ) : Part :=
  Finset.univ.filter fun x => (C x.val).testBit i

/-- One of the proposed smallest masks. -/
@[expose]
def seed (i : ℕ) : Part := read seedColumn i

/-- Allowed sizes of a smallest mask. -/
@[expose]
def Tiny (S : Part) : Prop := S.card = 4 ∨ S.card = 5 ∨ S.card = 9

/-- Underlying membership word. -/
@[expose]
def index (S : Part) : ℕ :=
  rank (fun j => decide ((j : ZMod 29) ∈ S)) 29

/-- Canonical smallest mask. -/
structure Reduced (S : Part) : Prop where
  tiny : Tiny S
  center : ∑ x ∈ S, x = 0
  least : ∀ a : ZMod 29, a ≠ 0 → index S ≤ index (pull a 0 S)

/-- Masks that can be made smaller by a dilation. -/
@[expose]
def smaller (C : ℕ → ℕ) : ℕ :=
  Plane.anyBit (fun k => gt C (fun j => C (((k + 1) * j) % 29)) 29) 28

variable {i n r : ℕ} {C : ℕ → ℕ} {S T : Part}

theorem mem_read {x : ZMod 29} : x ∈ read C i ↔ (C x.val).testBit i = true := by
  simp [read]

theorem bit_size (hi : i < width) (hr : r < 30) :
    (walk 30 C (fun _ => 1) 29 r).testBit i = true ↔ (read C i).card = r := by
  have h : (read C i).card ≤ 29 := by simpa [ZMod.card] using (read C i).card_le_univ
  rw [walk_bit hi (by simp) hr, sum_sites, ← Finset.card_filter]
  change (read C i).card % 30 = r ↔ _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem bit_center (hi : i < width) (h : (walk 29 C id 29 0).testBit i = true) :
    ∑ x ∈ read C i, x = 0 := by
  rw [walk_bit (g := id) hi (fun _ hj => hj.le) (by decide), sum_sites] at h
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h)
  rw [read, Finset.sum_filter]
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, id_eq, ZMod.natCast_zmod_val] using he

theorem rank_congr {f g : ℕ → Bool} (h : ∀ j < n, f j = g j) : rank f n = rank g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank, rank, ih (fun j hj => h _ (by omega)), h _ (by omega)]

theorem rank_inj {f g : ℕ → Bool} (h : rank f n = rank g n) {j : ℕ} (hj : j < n) :
    f j = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hf := rank_bound f n
    have hg := rank_bound g n
    rw [rank, rank] at h
    have ha : f n = g n := by
      cases hx : f n <;> cases hy : g n <;> try rfl
      all_goals simp [hx, hy] at h; omega
    rw [ha] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hh | rfl
    · exact ih (Nat.add_right_cancel h) hh
    exact ha

theorem index_inj (h : index S = index T) : S = T := by
  ext x
  unfold index at h
  have he := Bool.eq_iff_iff.mp (rank_inj h x.val_lt)
  simpa only [ZMod.natCast_zmod_val, decide_eq_true_iff] using he

theorem index_pull (C : ℕ → ℕ) (i d : ℕ) :
    rank (fun j => (C ((d * j) % 29)).testBit i) 29 = index (pull d 0 (read C i)) := by
  apply rank_congr
  intro j _
  rw [Bool.eq_iff_iff, decide_eq_true_iff, pull_mem, add_zero, mem_read,
    ← Nat.cast_mul, ZMod.val_natCast]

theorem index_read (C : ℕ → ℕ) (i : ℕ) :
    rank (fun j => (C j).testBit i) 29 = index (read C i) := by
  apply rank_congr
  intro j hj
  rw [Bool.eq_iff_iff, decide_eq_true_iff, mem_read, ZMod.val_natCast_of_lt hj]

theorem bit_least (hi : i < width) (h : (smaller C).testBit i = false)
    (a : ZMod 29) (ha : a ≠ 0) :
    index (read C i) ≤ index (pull a 0 (read C i)) := by
  have hh := a.val_lt
  have hn : a.val ≠ 0 := mt (ZMod.val_eq_zero _).mp ha
  by_contra! he
  apply Bool.eq_false_iff.mp h
  apply Plane.anyBit_iff.mpr
  refine ⟨a.val - 1, by omega, ?_⟩
  rw [gt_bit hi, Nat.sub_add_cancel (by omega), index_pull, ZMod.natCast_zmod_val, index_read]
  exact he

end ConductorDescent.Triples
