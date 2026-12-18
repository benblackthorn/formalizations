module

public import ConductorDescent.Interval.Peak.IndexThree

/-!
# The two period subgroups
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

/-- The left and right periods after choosing the least side. -/
structure Frame (p : ℕ) (K : Finset G) (m : ℕ) (H J : Finset G) : Prop where
  lo : 11 ≤ p
  n : Fintype.card G = 4*p-1
  count : K.card+2 = 2*p
  left : ClosedGroup H
  right : ClosedGroup J
  card : H.card = 1 ∨ H.card = 3
  eq : J.card = H.card
  period : Tight K m H K
  period' : Tight K⁻¹ m J K⁻¹

theorem Frame.flip (q : Frame p K m H J) : Frame p K⁻¹ m J H := by
  refine ⟨q.lo,q.n,by rw [card_inv,q.count],q.right,q.left,by rw [q.eq]; exact q.card,
    q.eq.symm,q.period',?_⟩
  rw [inv_inv]
  exact q.period

omit [Fintype G] in
theorem enlarge (s : Tight K m H K) (g : ClosedGroup H) (b : Box K A B) :
    Box K (A*H) B := by
  refine ⟨b.left.mono (g.inside _),b.right,?_⟩
  intro x hx y hy
  obtain ⟨v,hv,u,hu,rfl⟩ := mem_mul.mp hx
  rw [mul_inv_rev,mul_assoc]
  exact stable s g (g.inv hu) (b.edge hv hy)

omit [Fintype G] in
theorem completed (s : Tight K m H K) (g : ClosedGroup H) (b : Tight K m A B) :
    A*H = A := by
  refine (eq_of_subset_of_card_le (g.inside A) ?_).symm
  have := b.bound (enlarge s g b.toBox)
  have := b.size
  omega

omit [Fintype G] in
theorem completed_at (s : Tight K m H K) (g : ClosedGroup H) (b : Tight K m A B)
    {x : G} (hx : x ∈ A) : ({x} : Finset G)*H ⊆ A := by
  intro z hz
  rw [← completed s g b]
  exact mem_mul.mpr ⟨x,hx,_,ClosedGroup.member.mp hz,mul_inv_cancel_left _ _⟩

omit [Fintype G] in
theorem complete_size (s : Tight K m H K) (g : ClosedGroup H) (b : Tight K m A B) :
    H.card ∣ A.card := by
  rw [← completed s g b]
  exact g.right _

theorem Frame.scale (q : Frame p K m H J) : m+2 = 2*p+H.card := by
  have := q.count
  have := q.period.size
  omega

theorem Frame.parts (q : Frame p K m H J) (b : Tight K m A B) :
    H.card ∣ A.card ∧ H.card ∣ B.card :=
  ⟨complete_size q.period q.left b,
    q.eq ▸ complete_size q.period' q.right b.flip⟩

theorem Frame.gcd (q : Frame p K m H J) {d : ℕ}
    (gm : d ∣ m) (gn : d ∣ Fintype.card G) : d ≤ H.card := by
  have v := q.card
  have l := q.lo
  have n := q.n
  have w := q.scale
  rcases v with u|u
  · have r := Nat.dvd_sub gn (dvd_mul_of_dvd_right gm 2)
    exact Nat.le_of_dvd (by omega) (by rwa [show H.card=Fintype.card G-2*m by omega])
  have r := Nat.dvd_sub (dvd_mul_of_dvd_right gm 2) gn
  exact Nat.le_of_dvd (by omega) (by rwa [show H.card=2*m-Fintype.card G by omega])

end Rectangle

end ConductorDescent.Interval.Peak
