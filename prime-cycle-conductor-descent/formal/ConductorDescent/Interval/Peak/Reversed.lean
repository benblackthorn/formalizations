module

public import ConductorDescent.Interval.Peak.Periods

/-!
# Reversing all joins and completing both original rectangles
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
/-- Reverse the direction of the transition by interchanging its two endpoint sets. -/
@[expose] def turn (e : Edge p G) : Edge p G :=
  ⟨e.right,e.left,e.sizes.symm⟩

theorem turn_join (w : Joined e f K) : Joined (turn e) (turn f) K⁻¹ := by
  have eq {b : Edge p G} (z : b.support = K) : (turn b).support = K⁻¹ := by
    ext t
    rw [Edge.mem,mem_inv]
    constructor
    · intro h
      refine ⟨t⁻¹,z ▸ b.mem.mpr ?_,inv_inv _⟩
      rw [cuts_inv]
      exact h
    rintro ⟨s,hs,rfl⟩
    change 0 < cuts b.right b.left s⁻¹
    rw [cuts_inv]
    exact b.mem.mp (z.symm ▸ hs)
  refine ⟨eq w.first,eq w.second,by rw [card_inv,w.total],?_⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := mem_inv.mp ht
  change cuts e.right e.left s⁻¹ + cuts f.right f.left s⁻¹ = p
  rw [cuts_inv,cuts_inv,w.weight _ hs]

omit [Fintype G] in
/-- The one place the original markings are needed. -/
@[expose] def Protected (e f : Edge p G) :=
  ∀ H : Finset G, ClosedGroup H → H.card = 3 →
    e.left.card+1 = p → f.left.card+1 = p → e.left*H=e.left → f.left*H=f.left → False

omit [Fintype G] in
theorem extra_two (s : Tight K m H K) (g : ClosedGroup H) (three : H.card = 3)
    (k : K.card+2=2*p) (b : Box K e.left e.right) :
    (e.left.card=p → (e.left*H).card=e.left.card+2) ∧
    (e.left.card+1=p → e.left*H=e.left) := by
  have dv := g.dvd' (stable s g)
  have x := g.right e.left
  rw [three] at dv x
  have w := s.size
  have l := s.bound (enlarge s g b)
  have j := card_le_card (g.inside e.left)
  have z := e.sizes
  exact ⟨by omega,fun h => (eq_of_subset_of_card_le (g.inside _) (by omega)).symm⟩

theorem Frame.cover (q : Frame p K m H J) (w : e.support = K) :
    Tight K m (e.left*H) (e.right*J) := by
  have b := EdgeBox e q.lo (K := K) (fun _ h _ l => w ▸ e.hit h l)
  have r := (enlarge q.period' q.right (enlarge q.period q.left b).flip).flip
  rw [inv_inv] at r
  have u := q.period.bound r
  have l := card_le_card (q.left.inside e.left)
  have v := card_le_card (q.right.inside e.right)
  have sz := e.sizes
  have mo := q.scale
  have c := q.count
  have je := q.eq
  refine ⟨r,q.period.bound,?_⟩
  rcases q.card with h|h
  · omega
  rcases sz with sz|sz
  · have := (extra_two q.period q.left h c b).1 sz.1
    omega
  have h' : J.card = 3 := je.trans h
  have w' := (extra_two (e := turn e) q.period' q.right h' (by rw [card_inv,c]) b.flip).1 sz.1
  change (e.right*J).card=e.right.card+2 at w'
  omega

end Rectangle

end ConductorDescent.Interval.Peak
