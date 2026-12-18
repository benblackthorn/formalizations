module

public import ConductorDescent.Interval.Peak.FiberOutside
public import ConductorDescent.Interval.Peak.LocalMoment

/-!
# Index three is ruled out by summing over the three cosets
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Rectangle

open scoped Pointwise

variable {K A B C D H J : Finset G} {m h : ℕ}

variable {e : Edge p G}

theorem no_three (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (s : Tight K m H B) (g : ClosedGroup H) (idx : 3*H.card = Fintype.card G)
    (eq : e.support = K) (tot : K.card+2 = 2*p) : False := by
  have odd := Odd.of_dvd_nat (show Odd (Fintype.card G) from ⟨2*p-1,by omega⟩) g.order
  have sz := e.sizes
  obtain ⟨a,b⟩ := gap_size lo n tot s g (by omega)
  have size := s.size
  have c : B.card = H.card := by omega
  have r := EdgeBox e lo (K := K) (fun _ h _ j => eq ▸ e.hit h j)
  have step (x : G) : (slice e.left H x).card ≤ (slice e.right B x).card ∧
      (e.right.card = p → (slice e.left H x).Nonempty →
        (slice e.left H x).card + 2 ≤ (slice e.right B x).card) := by
    by_cases h : (slice e.left H x).Nonempty
    · have y := outside_point s g c eq (by omega) (card_pos.mp (by omega)) x
      have w := (small_fiber (part s g r h y) g odd (filter_subset _ _) b).2 (by omega)
      have v := slice_inter e.right B x
      omega
    have z := mt card_pos.mp h
    exact ⟨by omega,fun _ h' => False.elim (h h')⟩
  rcases sz with sz|sz
  · have l : (∑ x, Exit.visits e.left H x) ≤ ∑ x, Exit.visits e.right B x :=
      sum_le_sum (fun x _ => (step x).1)
    rw [Exit.first,Exit.first,c] at l
    have := le_of_mul_le_mul_left l g.positive
    omega
  obtain ⟨u,hu⟩ := r.left
  have point (x : G) : Exit.visits e.left H x + 2*Exit.visits {u} H x ≤
      Exit.visits e.right B x := by
    change (slice _ H x).card + 2*(slice _ H x).card ≤ (slice _ B x).card
    by_cases h : (slice {u} H x).Nonempty
    · have sub : slice {u} H x ⊆ slice e.left H x := by
        intro z hz
        obtain ⟨w,v⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨w,mem_singleton.mp v ▸ hu⟩
      have j := (step x).2 sz.1 (h.mono sub)
      have one : (slice {u} H x).card ≤ 1 := by
        rw [slice_card,← card_singleton u]
        exact card_le_card inter_subset_left
      omega
    have z := mt card_pos.mp h
    have l := (step x).1
    omega
  have l := sum_le_sum (s := univ) (fun x _ => point x)
  rw [sum_add_distrib,← mul_sum,Exit.first,Exit.first,Exit.first,c,card_singleton,
    mul_one,mul_comm 2,← mul_add] at l
  have := le_of_mul_le_mul_left l g.positive
  omega

theorem odd_index {h n : ℕ} (div : h ∣ n) (odd : Odd n)
    (small : 2*h < n) (ne : 3*h ≠ n) (a : n < 5*h) : False := by
  obtain ⟨t,rfl⟩ := div
  obtain ⟨j,e⟩ := Odd.of_dvd_nat odd (show t ∣ h*t from dvd_mul_left _ _)
  rcases lt_or_ge t 5 with low|high
  · rcases (show t = 1 ∨ t = 3 by omega) with rfl|rfl
    · rw [mul_one] at small
      omega
    exact ne (mul_comm _ _)
  exact a.not_ge (by rw [mul_comm 5]; exact Nat.mul_le_mul_left _ high)

theorem small_order {f : Edge p G} (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (s : Tight K m H B) (g : ClosedGroup H) (small : H.card ≤ B.card)
    (j : Joined e f K) : H.card = 1 ∨ H.card = 3 := by
  have odd : Odd (Fintype.card G) := ⟨2*p-1,by omega⟩
  have le := card_le_card (inside s.toBox g)
  have t := j.total
  by_contra neg
  obtain ⟨i,w⟩ := Odd.of_dvd_nat odd g.order
  have big : 3 < H.card := by omega
  refine no_sparse lo n s g big ?_ j
  by_contra! fail
  exact odd_index g.order odd (by omega)
    (fun idx => no_three lo n s g idx j.first j.total) fail

end Rectangle

end ConductorDescent.Interval.Peak
