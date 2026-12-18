module

public import ConductorDescent.Interval.Peak.ThreeMoves

/-!
# A move outside the stabilizer normalizes it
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

variable {t u : G}

omit [Fintype G] in
theorem ClosedGroup.pow (g : ClosedGroup H) (hu : u ∈ H) (n : ℕ) : u^n ∈ H := by
  induction n with
  | zero => rw [pow_zero];exact g.unit
  | succ n ih => rw [pow_succ];exact g.mul ih hu

theorem root (q : Frame p K m H J) (u : G) (h : u*u ∈ H) : u ∈ H := by
  have v := q.left.pow h (2*p)
  have n := q.n
  have := q.lo
  rwa [← sq,← pow_mul,show 2*(2*p)=Fintype.card G+1 by omega,
    pow_succ,pow_card_eq_one,one_mul] at v

omit [Fintype G] in
theorem separate (g : ClosedGroup H) (ne : u ∉ H) :
    Disjoint H (({u} : Finset G)*H) := by
  apply disjoint_left.mpr
  intro z hz hy
  apply ne
  simpa [mul_assoc] using g.mul hz (g.inv (ClosedGroup.member.mp hy))

theorem all_moves (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H) :
    near K H.card = H ∪ (({t}*H) ∪ ({t⁻¹}*H)) := by
  have in' : t⁻¹ ∈ near K H.card := nearby_inv.mpr ht
  have out' : t⁻¹ ∉ H := fun h => out (by simpa using q.left.inv h)
  have d : Disjoint ({t}*H) ({t⁻¹}*H) := by
    apply distinct q.left
    intro h
    exact out (root q t (by simpa using q.left.inv h))
  have part {z : G} (yes : z ∈ near K H.card) :
      ({z} : Finset G)*H ⊆ near K H.card := by
    intro y hy
    simpa using q.right_mul yes (ClosedGroup.member.mp hy)
  refine (eq_of_subset_of_card_le (union_subset q.unit
    (union_subset (part ht) (part in'))) ?_).symm
  rw [card_union_of_disjoint (disjoint_union_right.mpr
      ⟨separate q.left out,separate q.left out'⟩),
    card_union_of_disjoint d,card_singleton_mul,card_singleton_mul]
  have := three_moves q ⟨_,ht,out⟩
  omega

theorem normalizes (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (hu : u ∈ H) : t⁻¹*u*t ∈ H := by
  have v := q.left_mul hu ht
  rw [all_moves q ht out,mem_union,mem_union,ClosedGroup.member,ClosedGroup.member] at v
  have no : u*t ∉ H := fun h => out (by simpa using q.left.mul (q.left.inv hu) h)
  rcases v.resolve_left no with h|h
  · rwa [mul_assoc]
  rw [inv_inv] at h
  exact False.elim (no (root q _ (by simpa [mul_assoc] using q.left.mul hu h)))

theorem past (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (n : ℕ) (hu : u ∈ H) : (t^n)⁻¹*u*t^n ∈ H := by
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ,mul_inv_rev]
    simpa only [mul_assoc] using normalizes q ht out ih

end Rectangle

end ConductorDescent.Interval.Peak
