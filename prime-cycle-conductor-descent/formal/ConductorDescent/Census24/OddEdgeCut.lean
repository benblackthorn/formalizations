module

public import ConductorDescent.Census24.OddCoded

/-!
# An intersection test for a unique edge

Intersecting the occupied labels with their translate by d
finds all first endpoints of edges of difference d. Check both
intersections and the multiplicities of the two endpoints.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q x y : ℕ} {xs ys : Slots q} {a b : List ℕ}

/-- The difference as a nonnegative residue. -/
@[expose]
def jump (q x y : ℕ) := if y ≤ x then x-y else q-(y-x)

/-- The support mask of the initial endpoints of all d-edges. -/
@[expose]
def starts (q d : ℕ) (l : List ℕ) :=
  let m := positions (0::l)
  m &&& rotate q m d

/-- A unique edge of a nonzero difference in the first row. -/
@[expose]
def edgeCut (q x y : ℕ) (a b : List ℕ) : Bool :=
  let d := jump q x y
  x != y && Nat.beq ((0::a).count x) 1 && Nat.beq ((0::a).count y) 1 &&
    Nat.beq (starts q d a) (2^x) && Nat.beq (starts q d b) 0

variable [NeZero q]

private theorem jump_eq (s t : ZMod q) : jump q s.val t.val = (s-t).val := by
  unfold jump
  split
  · next h => exact (ZMod.val_sub h).symm
  next h =>
    have : NeZero (t-s) :=
      ⟨sub_ne_zero.mpr fun he => h (le_of_eq (congrArg ZMod.val he))⟩
    rw [← neg_sub t s, ZMod.val_neg_of_ne_zero, ZMod.val_sub (le_of_not_ge h)]

private theorem edge_bit (s t : ZMod q) (he : xs.map ZMod.val = a)
    {i j : ZMod q} (hi : i ∈ 0::xs) (hj : j ∈ 0::xs) (h : i-j = s-t) :
    (starts q (jump q s.val t.val) a).testBit i.val = true := by
  have hm : (0::xs).map ZMod.val = 0::a := by simp [he]
  rw [starts, Nat.testBit_and, Bool.and_eq_true, jump_eq, diff_val, ← h, sub_sub_cancel,
    positions_bit, positions_bit, ← hm]
  exact ⟨List.mem_map_of_mem hi,List.mem_map_of_mem hj⟩

private theorem find_endpoint (he : xs.map ZMod.val = a) (h : (0::a).count x = 1) :
    ∃ s : ZMod q, s.val = x ∧ (0::xs).count s = 1 := by
  have hm : (0::xs).map ZMod.val = 0::a := by simp [he]
  rw [← hm] at h
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp
    (List.count_pos_iff.mp (show 0 < ((0::xs).map ZMod.val).count x by omega))
  rw [List.count_map_of_injective _ _ (ZMod.val_injective _)] at h
  exact ⟨s,rfl,h⟩

theorem edge_cut (h : edgeCut q x y a b = true)
    (ha : xs.map ZMod.val = a) (hb : ys.map ZMod.val = b) : ∃ s t, Single xs ys s t := by
  simp only [edgeCut, Bool.and_eq_true, Nat.beq_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨hne,hx⟩,hy⟩,hu⟩,hv⟩ := h
  obtain ⟨s,rfl,hs⟩ := find_endpoint ha hx
  obtain ⟨t,rfl,ht⟩ := find_endpoint ha hy
  refine ⟨s,t,fun he => hne (congrArg ZMod.val he),hs,ht,?_,?_⟩
  · intro i hi j hj he
    have hh := edge_bit s t ha hi hj he
    rw [hu, Nat.testBit_two_pow, decide_eq_true_eq] at hh
    have hi' := ZMod.val_injective _ hh
    subst i
    exact ⟨rfl,sub_right_inj.mp he⟩
  intro i hi j hj he
  have hh := edge_bit s t hb hi hj he
  rw [hv, Nat.zero_testBit] at hh
  contradiction

end ConductorDescent.Census24.OddLabels
