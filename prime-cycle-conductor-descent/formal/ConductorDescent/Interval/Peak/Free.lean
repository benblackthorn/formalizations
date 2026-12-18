module

public import ConductorDescent.Interval.Peak.SparseCosets

/-!
# The unmarked even sites meet each unmarked triple once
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

variable {O M V N : Finset G} {t x : G}

/-- The unmarked sites of even height. -/
@[expose] noncomputable def free (O M : Finset G) := Oᶜ \ M

/-- Among 4p−1 sites, O has size 2p and the p−1 marked sites lie outside O and satisfy MH = M. -/
structure Marked (p : ℕ) (G : Type u) [Group G] [Fintype G] (H O M : Finset G) : Prop where
  n : Fintype.card G = 4*p-1
  odd : O.card = 2*p
  mark : M.card+1=p
  even : M ⊆ Oᶜ
  holds : M*H=M

theorem Marked.size (a : Marked p G H O M) : (free O M).card = p := by
  rw [free,card_sdiff_of_subset a.even,card_compl]
  have := a.n
  have := a.odd
  have := a.mark
  omega

theorem Marked.stay (a : Marked p G H O M) (hx : x ∈ M) (ht : t ∈ H) :
    x*t ∈ M := by
  rw [← a.holds]
  exact mem_mul.mpr ⟨_,hx,_,ht,rfl⟩

theorem Marked.outside (a : Marked p G H O M) (hx : x ∈ O) : x ∉ M :=
  fun h => mem_compl.mp (a.even h) hx

theorem Marked.keeps (a : Marked p G H O M) (g : ClosedGroup H)
    (ht : t ∈ H) : x*t ∈ M ↔ x ∈ M :=
  ⟨fun h => by simpa using a.stay h (g.inv ht),fun h => a.stay h ht⟩

theorem Marked.leave (a : Marked p G H O M) (ht : t ∈ H) :
    ((Oᶜ).filter fun x => x*t ∈ O) ⊆ free O M := by
  intro x hx
  obtain ⟨e,f⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨e,fun h => a.outside f (a.stay h ht)⟩

theorem Marked.bound (a : Marked p G H O M) (ht : t ∈ H) : cross O t ≤ p := by
  rw [← cross_compl,cross,compl_compl]
  exact (card_le_card (a.leave ht)).trans_eq a.size

theorem Marked.sparse (a : Marked p G H O M)
    (all : ∀ t ∈ H, t ≠ 1 → cross O t = p) : Sparse H (free O M) := by
  intro t ht ne
  have h := all t ht ne
  rw [← cross_compl,cross,compl_compl] at h
  have eq := eq_of_subset_of_card_le (a.leave ht) (a.size.trans h.symm).le
  rw [cuts,card_eq_zero,eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨a,b⟩ := mem_filter.mp hx
  rw [← eq] at a
  exact mem_compl.mp (mem_sdiff.mp b).1 (mem_filter.mp a).2

theorem thin_even (g : ClosedGroup H) (a : Marked p G H O M) (b : Marked p G H V N)
    (dv : ∀ t, p ∣ cross O t + cross V t) :
    Sparse H (free O M) ∧ Sparse H (free V N) := by
  have tot := subgroup_total a.n a.odd b.odd dv H g.unit
    (fun _ ht => by rw [sq]; exact g.mul ht ht)
  let F (t : G) := cross O t + cross V t + if t=1 then 2*p else 0
  have bound (t : G) (ht : t ∈ H) : F t ≤ 2*p := by
    by_cases z : t = 1
    · simp [F,z,cross_one]
    have := a.bound ht
    have := b.bound ht
    unfold F
    rw [ite_eq_right z]
    omega
  have eq : ∑ t ∈ H, F t = ∑ _t ∈ H, 2*p := by
    unfold F
    rw [sum_add_distrib,sum_ite_eq' H,ite_eq_left g.unit,tot,sum_const,smul_eq_mul]
  have high (t : G) (ht : t ∈ H) (ne : t ≠ 1) : cross O t = p ∧ cross V t = p := by
    have l := (sum_eq_sum_iff_of_le bound).mp eq t ht
    unfold F at l
    rw [ite_eq_right ne] at l
    have := a.bound ht
    have := b.bound ht
    omega
  exact ⟨a.sparse (fun _ h z => (high _ h z).1),b.sparse (fun _ h z => (high _ h z).2)⟩

end Rectangle

end ConductorDescent.Interval.Peak
