module

public import ConductorDescent.Census24.OddFibres

/-!
# A nonzero difference cannot come from just one directed edge

At a lag occurring on that edge its endpoints must both have
five sites and the two sets of sites must be translates. Their
sums determine the translating lag, since five is a unit modulo
twenty-four. This leaves room for only one site at each end.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {u v : Word q} {x y : ZMod q}

/-- Every occurrence of this label difference has the specified endpoints. -/
structure Alone (u v : Word q) (x y : ZMod q) : Prop where
  left : ∀ i j, label q (u i) - label q (u j) = x - y →
    label q (u i) = x ∧ label q (u j) = y
  right : ∀ i j, label q (v i) - label q (v j) ≠ x - y

variable [NeZero q]

private theorem translate (hq : q.Coprime 5) (hp : Pooled u v) (h : Alone u v x y)
    (hn : x ≠ y) (hx : (sites u x).card ≤ 5) (hy : (sites u y).card ≤ 5)
    {i j : ZMod 24} (hi : i ∈ sites u x) (hj : j ∈ sites u y) :
    (sites u x).card = 5 ∧
      ∑ b ∈ sites u y, b = (∑ a ∈ sites u x, a) - (5 : ℕ) • (i-j) := by
  let t := i-j
  let s := sites (differences u t) (x-y)
  have ht : t ≠ 0 := sub_ne_zero.mpr fun e =>
    hn ((mem_sites.mp hi).symm.trans (e ▸ mem_sites.mp hj))
  have ha : i ∈ s := by
    rw [mem_sites, differences, map_sub, mem_sites.mp hi, show i-t = j from sub_sub_cancel _ _,
      mem_sites.mp hj]
  have hb : sites (differences v t) (x-y) = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨k,hk⟩
    rw [mem_sites, differences, map_sub] at hk
    exact h.right _ _ hk
  have hc (a : ZMod 24) (ha : a ∈ s) : a ∈ sites u x ∧ a-t ∈ sites u y := by
    rw [mem_sites, differences, map_sub] at ha
    rw [mem_sites, mem_sites]
    exact h.left _ _ ha
  have hd : 5 ≤ s.card := by
    have he := edge_dvd hq hp ht (sub_ne_zero.mpr hn)
    rw [hb, card_empty, add_zero] at he
    exact Nat.le_of_dvd (card_pos.mpr ⟨_,ha⟩) he
  have hs : s = sites u x :=
    eq_of_subset_of_card_le (fun a h => (hc a h).1) (hx.trans hd)
  have he : Set.InjOn (fun a => a-t) (s : Set (ZMod 24)) :=
    fun _ _ _ _ => sub_left_inj.mp
  have hf : s.image (fun a => a-t) = sites u y :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun a h => (hc a h).2)
      (by rw [card_image_iff.mpr he]; exact hy.trans hd)
  rw [hs] at hd
  have hh := hx.antisymm hd
  refine ⟨hh,?_⟩
  rw [← hf, sum_image he, hs, sum_sub_distrib, sum_const, hh]

theorem no_edge (hq : q.Coprime 5) (hp : Pooled u v) (h : Alone u v x y) (hn : x ≠ y)
    (hx : (sites u x).card ≤ 5) (hy : (sites u y).card ≤ 5)
    (hu : (sites u x).Nonempty) (hv : (sites u y).Nonempty) : False := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  have hc := translate hq hp h hn hx hy hi hj
  have ht : (sites u x).card ≤ 1 := by
    refine card_le_one_iff.mpr fun {a b} ha hb => ?_
    have he := (translate hq hp h hn hx hy ha hj).2.symm.trans
      (translate hq hp h hn hx hy hb hj).2
    rw [sub_right_inj, nsmul_eq_mul, nsmul_eq_mul] at he
    have h₅ : IsUnit ((5 : ℕ) : ZMod 24) :=
      (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 24)).isUnit
    exact sub_left_inj.mp (h₅.mul_right_inj.mp he)
  rw [hc.1] at ht
  omega

end ConductorDescent.Census24.OddLabels
