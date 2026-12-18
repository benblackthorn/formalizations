module

public import ConductorDescent.Interval.Peak.Extend

/-!
# The small moves generate the whole group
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

/-- Right periods of a finite set. -/
@[expose] noncomputable def periods (A : Finset G) :=
  univ.filter fun u => ∀ x ∈ A, x*u ∈ A

theorem period_mem {u : G} : u ∈ periods A ↔ ∀ x ∈ A, x*u ∈ A := by
  simp only [periods,mem_filter,mem_univ,true_and]

theorem period_group (A : Finset G) : ClosedGroup (periods A) := by
  refine ⟨period_mem.mpr (fun x h => by simpa using h),?_,?_⟩
  · intro x hx y hy
    exact period_mem.mpr (fun u hu => by
      rw [← mul_assoc]
      exact period_mem.mp hy _ (period_mem.mp hx _ hu))
  intro u hu
  have sub : A*{u} ⊆ A := by
    intro v hv
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hv
    rw [mem_singleton.mp hy]
    exact period_mem.mp hu _ hx
  have eq := eq_of_subset_of_card_le sub (by rw [card_mul_singleton])
  apply period_mem.mpr
  intro x hx
  obtain ⟨y,hy,v,hv,rfl⟩ := mem_mul.mp (show x ∈ A*{u} from eq.symm ▸ hx)
  rwa [mem_singleton.mp hv,mul_inv_cancel_right]

theorem in_periods (sub : A*D ⊆ A) : D ⊆ periods A :=
  fun _ hu => period_mem.mpr (fun x hx => sub (mem_mul.mpr ⟨x,hx,_,hu,rfl⟩))

theorem span (D : Finset G) :
    ∃ L, ClosedGroup L ∧ D ⊆ L ∧ ∀ A, ClosedGroup A → D ⊆ A → L ⊆ A := by
  let L := univ.filter fun u => ∀ A, ClosedGroup A → D ⊆ A → u ∈ A
  have mem {u : G} : u ∈ L ↔ ∀ A, ClosedGroup A → D ⊆ A → u ∈ A := by
    simp only [L,mem_filter,mem_univ,true_and]
  refine ⟨L,⟨mem.mpr (fun _ g _ => g.unit),?_,?_⟩,
    fun _ hu => mem.mpr (fun _ _ a => a hu),fun _ g a _ h => mem.mp h _ g a⟩
  · exact fun _ x _ y => mem.mpr (fun A g a => g.mul (mem.mp x A g a) (mem.mp y A g a))
  exact fun _ x => mem.mpr (fun A g a => g.inv (mem.mp x A g a))

theorem proper_bound (q : Frame p K m H J) (g : ClosedGroup D) (ne : D ≠ univ) :
    D.card < K.card := by
  have lt : D.card < Fintype.card G := by rwa [card_lt_iff_ne_univ]
  have n := q.n
  have l := q.lo
  have w := q.count
  have o : Odd (Fintype.card G) := ⟨2*p-1,by omega⟩
  obtain ⟨r,z⟩ := g.order
  obtain ⟨j,e⟩ := Odd.of_dvd_nat o (show r ∣ Fintype.card G from ⟨D.card,z.trans (mul_comm _ _)⟩)
  have ge : 3 ≤ r := by
    by_contra! bad
    rw [show r=1 by omega,mul_one] at z
    omega
  have := Nat.mul_le_mul_left D.card ge
  omega

theorem generates (q : Frame p K m H J) (more : ∃ t ∈ near K H.card, t ∉ H)
    (g : ClosedGroup D) (sub : near K H.card ⊆ D) : D = univ := by
  by_contra proper
  obtain ⟨L,l,u,v⟩ := span (near K H.card)
  have small := (card_le_card (v _ g sub)).trans_lt (proper_bound q g proper)
  let P := fun A B => Tight K m A B ∧ 1 ∈ A ∧ A ⊆ L
  obtain ⟨A,B,⟨b,one,r⟩,max⟩ := pick P (fun A _ => A.card)
    ⟨H,K,q.period,q.left.unit,q.unit.trans u⟩
  have t := card_le_card r
  have w := q.period.size
  have c := b.size
  have add : A*near K H.card ⊆ A := by
    intro z hz
    by_contra out
    have inL : z ∈ L := by
      obtain ⟨a,ha,y,hy,rfl⟩ := mem_mul.mp hz
      exact l.mul (r ha) (u hy)
    have side : ({z} : Finset G)*H ⊆ L := by
      intro y hy
      simpa using l.mul inL (u (q.unit (ClosedGroup.member.mp hy)))
    have ub := max _ _ ⟨adjoin q b (by omega) hz out,mem_union.mpr (.inl one),
      union_subset r side⟩
    rw [gain q b out] at ub
    have := q.left.positive
    omega
  have eq : A = L := by
    refine Subset.antisymm r (fun z hz => ?_)
    simpa using period_mem.mp (v _ (period_group A) (in_periods add) hz) 1 one
  rw [eq] at b
  have le := q.gcd (multiple b l) l.order
  have same := eq_of_subset_of_card_le (q.unit.trans u) le
  obtain ⟨z,hz,bad⟩ := more
  exact bad (same.symm ▸ u hz)

end Rectangle

end ConductorDescent.Interval.Peak
