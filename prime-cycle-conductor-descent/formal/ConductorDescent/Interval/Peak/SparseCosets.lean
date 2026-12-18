module

public import ConductorDescent.Interval.Peak.Reversed

/-!
# Counting visits to a set meeting each coset at most once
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

variable {S T : Finset G} {e f : Edge p G} {u : G}

/-- Each left coset contains at most one member. -/
@[expose] def Sparse (H T : Finset G) :=
  ∀ ⦃t⦄, t ∈ H → t ≠ 1 → cuts T T t = 0

omit [Fintype G] in
theorem Sparse.at_most (s : Sparse H T) (g : ClosedGroup H) (x : G) :
    (slice T H x).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨l,m⟩ := mem_filter.mp ha
  obtain ⟨r,n⟩ := mem_filter.mp hb
  by_contra ne
  have z := s (g.mul (g.inv l) r) (mt inv_mul_eq_one.mp ne)
  have pos : 0 < cuts T T (a⁻¹*b) := by
    exact card_pos.mpr ⟨x*a,mem_filter.mpr ⟨m,by simpa [mul_assoc] using n⟩⟩
  omega

omit [Fintype G] in
theorem coset_sum (S T H : Finset G) (x : G) :
    (∑ t ∈ H, cuts S T (x*t)) = ∑ a ∈ S, (slice T H (a*x)).card := by
  simp only [cuts,slice,card_filter,mul_assoc]
  rw [sum_comm]

omit [Fintype G] in
theorem Sparse.upper (s : Sparse H T) (g : ClosedGroup H) (S : Finset G) (x : G) :
    (∑ t ∈ H, cuts S T (x*t)) ≤ S.card := by
  rw [coset_sum]
  exact (sum_le_sum (s := S) (fun y _ => s.at_most g (y*x))).trans (by simp)

theorem sparse_span (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (w : Joined e f K) (g : ClosedGroup H) (three : H.card = 3)
    (l : e.left.card+1=p) (r : f.left.card+1=p)
    (a : Sparse H e.right) (b : Sparse H f.right) : False := by
  have h (x : G) : Exit.visits K H x ≤ 1 := by
    have z : (∑ _t ∈ slice K H x, p) ≤
        ∑ t ∈ H, (cuts e.left e.right (x*t) + cuts f.left f.right (x*t)) := by
      apply (sum_le_sum (s := slice K H x)
        (g := fun t => cuts e.left e.right (x*t) + cuts f.left f.right (x*t))
        (fun t ht => (w.weight (x*t) (mem_filter.mp ht).2).ge)).trans
      exact sum_le_sum_of_subset (filter_subset _ _)
    rw [sum_const,smul_eq_mul,sum_add_distrib] at z
    have := a.upper g e.left x
    have := b.upper g f.left x
    change (slice K H x).card ≤ 1
    by_contra! bad
    have := Nat.mul_le_mul_right p bad
    omega
  have v := sum_le_sum (s := univ) (fun x _ => h x)
  rw [Exit.first,three,sum_const,smul_eq_mul,card_univ,mul_one] at v
  have := w.total
  omega

end Rectangle

end ConductorDescent.Interval.Peak
