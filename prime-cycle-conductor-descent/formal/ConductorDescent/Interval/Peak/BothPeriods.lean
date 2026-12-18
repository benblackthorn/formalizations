module

public import ConductorDescent.Interval.Peak.Reversed

/-!
# Finding the second period from a completed row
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

variable {e f : Edge p G}

omit [Fintype G] in
theorem unit_card (s : Tight K m H B) (g : ClosedGroup H) (one : H.card=1) :
    B = K := by
  have ub := s.bound (start (s.right.mono (inside s.toBox g)))
  rw [card_singleton] at ub
  have := s.size
  exact eq_of_subset_of_card_le (inside s.toBox g) (by omega)

theorem other_period (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (c : K.card+2 = 2*p) (s : Tight K m H K) (g : ClosedGroup H) (three : H.card=3)
    (eq : e.support = K) (full : e.left.card=p) :
    ∃ J, Frame p K m H J := by
  have w := s.size
  have y := e.sizes
  have b := EdgeBox e lo (K := K) (fun _ h _ l => eq ▸ e.hit h l)
  have u := (extra_two s g three c b).1 full
  have r : Tight K m (e.left*H) e.right := ⟨enlarge s g b,s.bound,by omega⟩
  obtain ⟨J,Z,j,t,_⟩ := least_side r.flip (by omega)
  have h := Nat.dvd_sub (dvd_mul_of_dvd_right (multiple t j) 2) j.order
  rw [show 2*m - Fintype.card G = 3 by omega] at h
  have z : J.card = 3 := by
    rcases (Nat.dvd_prime (show Nat.Prime 3 by decide)).mp h with eq|eq
    · have d := t.size
      rw [unit_card t j eq,card_inv] at d
      omega
    exact eq
  have gap := (gap_size lo n (K := K⁻¹) (by rw [card_inv,c]) t j (by omega)).2
  have sub := inside t.toBox j
  rw [card_sdiff_of_subset sub] at gap
  have same := eq_of_subset_of_card_le sub (by omega)
  rw [same] at t
  exact ⟨J,lo,n,c,g,j,.inr three,z.trans three.symm,s,t⟩

theorem both_periods (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (s : Tight K m H B) (g : ClosedGroup H) (small : H.card ≤ B.card)
    (w : Joined e f K) (safe : Protected e f) : ∃ J, Frame p K m H J := by
  have c := w.total
  rcases small_order lo n s g small w with one|three
  · have same := unit_card s g one
    subst B
    have sub : ({1} : Finset G) = H :=
      eq_of_subset_of_card_le (singleton_subset_iff.mpr g.unit) (by rw [one,card_singleton])
    have co := s.size
    refine ⟨H,lo,n,c,g,g,.inl one,rfl,s,?_⟩
    rw [← sub]
    exact ⟨start (by rw [← card_pos,card_inv]; omega),s.bound.flip,
      by rw [card_singleton,card_inv]; omega⟩
  have gap := (gap_size lo n c s g (by omega)).2
  have sub := inside s.toBox g
  rw [card_sdiff_of_subset sub] at gap
  have same := eq_of_subset_of_card_le sub (by omega)
  subst B
  rcases e.sizes with r|r
  · exact other_period lo n c s g three w.first r.1
  rcases f.sizes with v|v
  · exact other_period lo n c s g three w.second v.1
  exfalso
  exact safe H g three r.2 v.2
    ((extra_two s g three c (EdgeBox e lo (fun _ x _ y => w.first ▸ e.hit x y))).2 r.2)
    ((extra_two s g three c (EdgeBox f lo (fun _ x _ y => w.second ▸ f.hit x y))).2 v.2)

end Rectangle

end ConductorDescent.Interval.Peak
