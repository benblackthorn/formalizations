module

public import Cyc22EraseLiveThreeAscend
public import Mathlib.Data.ZMod.Basic

public section

/- Parity forced on the *overlap* packet, not on the visible row sum
   alone. This uses the literal odd coefficient eleven. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
open scoped BigOperators Classical
open First (Packet dot flat)

/-- Sum of seed convolutions on the common triad positions. -/
@[expose] def trace (r : Dyad) (t s : Triad) : Packet :=
  gather (Triple.triple t ∩ Triple.triple s)
    (fun j => times (Triple.seed P t j) (Triple.seed (reverse r) s j))

theorem bitEq (x y : ℤ) : x % 2 = y % 2 ↔ (x : ZMod 2) = (y : ZMod 2) :=
  (ZMod.intCast_eq_intCast_iff' x y 2).symm

theorem bitZero (x : ℤ) : x % 2 = 0 ↔ (x : ZMod 2) = 0 := by
  simpa only [Int.cast_zero, show (0:ℤ) % 2 = 0 by decide] using bitEq x 0

theorem bitOne (x : ℤ) : x % 2 = 1 ↔ (x : ZMod 2) = 1 := by
  simpa only [Int.cast_one, show (1:ℤ) % 2 = 1 by decide] using bitEq x 1

theorem even_difference {r : Dyad} {t s : Triad} {M : Finset Axis}
    (z : flat (stroke P r t s M)) (x k : Axis) :
    trace r t s x % 2 = trace r t s k % 2 := by
  let a := gather M (fun i =>
    times (Triple.keyWave P t i) (Triple.keyWave (reverse r) s (-i)))
  have e : 2 * a x - 11 * trace r t s x = 2 * a k - 11 * trace r t s k :=
    (z x).trans (z k).symm
  have f := congrArg (fun w : ℤ => (w : ZMod 2)) e
  simp only [Int.cast_sub, Int.cast_mul,     show ((2:ℤ) : ZMod 2) = 0 by decide,
    show ((11:ℤ) : ZMod 2) = 1 by decide, zero_mul, one_mul, zero_sub] at f
  apply (bitEq _ _).mpr
  simpa only [neg_neg] using congrArg (fun z : ZMod 2 => -z) f

theorem times_dot (j : Axis) (b : Packet) (k : Axis) :
    times (dot j) b k = b (k-j) := by
  unfold times dot
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left rfl,one_mul]
  · intro i _ n
    rw [ite_eq_right n,zero_mul]
  · simp

theorem times_sub (b c a : Packet) (k : Axis) :
    times (b-c) a k = times b a k - times c a k := by
  simp only [times,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

/-- Double difference of point masses from the two possible dyad assignments. -/
@[expose] def notch (r : Dyad) (x y k : Axis) : ℤ :=
  let a := -(r.1)*x + -(r.2)*y
  let b := -(r.1)*y + -(r.2)*x
  (dot a (k-y) - dot b (k-y)) - (dot a (k-x) - dot b (k-x))

theorem notch_read (r : Dyad) (x y k : Axis) :
    times (Triple.cross P x y) (Triple.cross (reverse r) x y) k = notch r x y k := by
  simp only [Triple.cross,P,reverse,zero_mul,one_mul,zero_add,times_sub,
    times_dot,Pi.sub_apply,notch]

/-- Three cyclic notch contributions around the normalized triad. -/
@[expose] def count (y : Axis) (r : Dyad) (k : Axis) : ℤ :=
  notch r 1 y k + (notch r y 0 k + notch r 0 1 k)

theorem read_all (r : Dyad) {y : Axis} (sep : Separate (I y)) (k : Axis) :
    trace r (I y) (I y) k = count y r k := by
  have a : (0:Axis) ≠ y := sep.2.1
  have b : (1:Axis) ≠ y := sep.2.2
  have c : (0:Axis) ≠ 1 := by decide
  have o : (0:Axis) ∉ ({1,y} : Finset Axis) := by simp [a,c]
  have n : (1:Axis) ∉ ({y} : Finset Axis) := by simp [b]
  rw [trace,Finset.inter_self,gather]
  change (∑ j ∈ ({0,1,y} : Finset Axis),
    times (Triple.seed P (I y) j) (Triple.seed (reverse r) (I y) j) k) = _
  rw [Finset.sum_insert o,Finset.sum_insert n,Finset.sum_singleton]
  simp only [Triple.seed,I,ite_true,ite_eq_right (Ne.symm a),ite_eq_right (Ne.symm b),
    ite_eq_right (Ne.symm c),notch_read,count]

theorem three_card {t : Triad} (st : Separate t) : (Triple.triple t).card = 3 := by
  have a : t.1 ∉ ({t.2.1,t.2.2} : Finset Axis) := by simp [st.1,st.2.1]
  have b : t.2.1 ∉ ({t.2.2} : Finset Axis) := by simp [st.2.2]
  rw [Triple.triple,Finset.card_insert_of_notMem a,Finset.card_insert_of_notMem b,
    Finset.card_singleton]

theorem middle {y : Axis} {s : Triad} (sep : Separate (I y)) (last : Separate s)
    (ord : Order.Rise s) (three : (Triple.triple (I y) ∩ Triple.triple s).card = 3) :
    s = I y := by
  have eq : Triple.triple s = Triple.triple (I y) := by
    have a : Triple.triple (I y) ∩ Triple.triple s = Triple.triple (I y) := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun _ h => (Finset.mem_inter.mp h).1
      rw [three,three_card sep]
    have b : Triple.triple (I y) ∩ Triple.triple s = Triple.triple s := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun _ h => (Finset.mem_inter.mp h).2
      rw [three,three_card last]
    exact b.symm.trans a
  obtain ⟨x,u,v⟩ := s
  change x.val < u.val ∧ u.val < v.val at ord
  have all (j : Axis) (h : j ∈ Triple.triple (x,u,v)) : j = 0 ∨ j = 1 ∨ j = y := by
    rw [eq] at h
    simpa [I,Triple.triple] using h
  have b := all u (by simp [Triple.triple])
  have c := all v (by simp [Triple.triple])
  have one : (1:Axis).val = 1 := by decide
  have zero : (0:Axis).val = 0 := by decide
  have positive : 0 < u.val := Nat.zero_lt_of_lt ord.1
  have high : 1 < v.val := lt_of_le_of_lt positive ord.2
  have vy : v = y := by
    rcases c with g|g|g
    · rw [g,zero] at high
      exact ((by decide : ¬ (1:ℕ) < 0) high).elim
    · rw [g,one] at high
      exact (Nat.lt_irrefl _ high).elim
    exact g
  have u1 : u = 1 := by
    rcases b with f|f|f
    · rw [f,zero] at positive
      exact (Nat.lt_irrefl _ positive).elim
    · exact f
    rw [f,vy] at ord
    exact (Nat.lt_irrefl _ ord.2).elim
  have x0 : x = 0 := by
    rw [u1,one] at ord
    by_contra h
    exact Order.keys h ((Nat.lt_one_iff.mp ord.1).trans zero.symm)
  rw [x0,u1,vy]; rfl

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Parity
end
