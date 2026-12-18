module

public import ConductorDescent.Interval.Peak.Initial

/-!
# An initial lag cannot be the midpoint of two other occupied cosets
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

variable {t k a : G} {i j : ℕ}

omit [Fintype G] in
theorem no_wrap (g : ClosedGroup H) (hi : (t^i)⁻¹*a ∈ H)
    (low : ∀ j < i, (t^j)⁻¹*a ∉ H)
    (pos : 0 < j) (full : t^j ∈ H) : i < j := by
  by_contra! ge
  apply low (i-j) (by omega)
  have v := g.mul full hi
  have e : t^i = t^(i-j)*t^j := by rw [← pow_add,Nat.sub_add_cancel ge]
  rwa [e,mul_inv_rev,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul] at v

theorem half_cover (q : Frame p K m H J) (ht : t ∈ near K H.card)
    (out : t ∉ H) (pos : 0 < i+j) (full : t^(i+j) ∈ H)
    (u : ∀ s ≤ i, t^s*k ∈ K) (v : ∀ s ≤ j, t^s*k ∈ K) (x : G) :
    x*k ∈ K ∨ x⁻¹*k ∈ K := by
  obtain ⟨r,mem,low⟩ := first_power q ht out x
  have bound := no_wrap q.left mem low pos full
  by_cases le : r ≤ i
  · left
    have := stable q.period q.left (forward q ht out r mem) (u r le)
    simpa only [mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left] using this
  right
  have l : i+j-r ≤ j := by omega
  have h := stable q.period q.left (q.left.inv full) (v _ l)
  have e : t^(i+j) = t^(i+j-r)*t^r := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [e,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at h
  simpa [mul_assoc] using stable q.period q.left (q.left.inv mem) h

omit [Fintype G] in
theorem right_test {x : G} : x ∈ K*{k⁻¹} ↔ x*k ∈ K := by
  constructor
  · intro h
    obtain ⟨a,ha,u,hu,rfl⟩ := mem_mul.mp h
    rwa [mem_singleton.mp hu,inv_mul_cancel_right]
  exact fun h => mem_mul.mpr ⟨_,h,_,mem_singleton_self _,mul_inv_cancel_right _ _⟩

theorem middle (q : Frame p K m H J) (ht : t ∈ near K H.card) (out : t ∉ H)
    (start : First K H t k) (ha : a*k ∈ K) (hb : a⁻¹*k ∈ K) : a ∈ H := by
  by_contra ne
  obtain ⟨i,hi,li⟩ := first_power q ht out a
  obtain ⟨j,hj,lj⟩ := first_power q ht out a⁻¹
  have pos : 0 < i+j := by
    by_contra! neg
    exact ne (by simpa [show i=0 by omega] using hi)
  have u := prefix_lags q ht out start hi li ha
  have v := prefix_lags q ht out start hj lj hb
  have cover := half_cover q ht out pos (full_turn q ht out hi hj) u v
  have sub : (univ : Finset G) ⊆ (K*{k⁻¹}) ∪ (K*{k⁻¹})⁻¹ := by
    intro x _
    rw [mem_union,mem_inv',right_test,right_test]
    exact cover x
  have bound := (card_le_card sub).trans (card_union_le _ _)
  rw [card_univ,card_inv,card_mul_singleton] at bound
  have := q.n
  have := q.count
  omega

theorem first_weight {e : Edge p G} (q : Frame p K m H J) (ht : t ∈ near K H.card)
    (out : t ∉ H) (start : First K H t k) (eq : e.support = K) :
    cuts e.left e.right k ≤ H.card := by
  obtain ⟨x,hx,y,hy,h⟩ := e.product (eq.symm ▸ start.1)
  apply card_le_card_of_injOn (fun z => z⁻¹*x)
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    apply middle q ht out start
    · rw [← h,mul_assoc,mul_inv_cancel_left,← eq]
      exact e.hit a hy
    rw [mul_inv_rev,inv_inv,mul_assoc,← eq]
    exact e.hit hx b
  exact fun _ _ _ _ h => inv_injective (mul_right_cancel h)

end Rectangle

end ConductorDescent.Interval.Peak
