module

public import ConductorDescent.Interval.Peak.Steps

/-!
# Every nonzero absolute difference used occurs at least three times
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary Rectangle

namespace Balanced

variable {a b : Fin 3 → ℤ} {d : ℤ} {i j : Step} {e f : Edge p G}
  {R S : Slots p (Fin 3) G}

/-- One mark cannot supply p transitions to two disjoint targets at a single lag. -/
theorem separated {K : Finset G} (w : Joined e f K) (lo : 11 ≤ p)
    (l : Shorter R i e) (r : Shorter R j f) (ne : i ≠ j) : Protected e f := by
  intro H _ _ le lf _ _
  have i₀ : i.1 = none := by
    rw [l.1] at le
    have := R.card_sites (by omega : 0 < p) i.1
    split at this <;> first | assumption | omega
  have j₀ : j.1 = none := by
    rw [r.1] at lf
    have := R.card_sites (by omega : 0 < p) j.1
    split at this <;> first | assumption | omega
  have eq : e.left = f.left := by rw [l.1,r.1,i₀,j₀]
  have := w.total
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < K.card by omega)
  let X := e.left.filter (fun x => x*t ∈ e.right)
  let Y := f.left.filter (fun x => x*t ∈ f.right)
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro x hx hy
    have u := (mem_filter.mp hx).2
    have v := (mem_filter.mp hy).2
    rw [l.2.1,Slots.mem_sites] at u
    rw [r.2.1,Slots.mem_sites] at v
    exact ne (Prod.ext (i₀.trans j₀.symm) (u.symm.trans v))
  have sub : X ∪ Y ⊆ e.left := by
    apply union_subset (filter_subset _ _)
    exact (filter_subset _ _).trans eq.symm.subset
  have size := card_le_card sub
  rw [card_union_of_disjoint dis] at size
  have eq' : X.card + Y.card = p := w.weight t ht
  omega

omit [Group G] in
theorem Shorter.turning (l : Shorter R i e) : Shorter R i.swap (turn e) :=
  ⟨l.2.1,l.1,l.2.2.symm⟩

theorem no_same (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (h : Slots.Divisible R S a b) (ne : d ≠ 0)
    (one : (edges a d).card = 2) (other : (edges b d).card = 0) : False := by
  obtain ⟨i,j,diff,hi⟩ := card_eq_two.mp one
  have dv (t : G) : p ∣ count R i t + count R j t := by
    have e := h d ne t
    rwa [total,total,hi,card_eq_zero.mp other,sum_empty,add_zero,sum_insert
      (by simpa using diff),sum_singleton] at e
  rcases kind R pp.pos ne (i := i) (by rw [hi]; simp) with w | ⟨e,l⟩ <;>
    rcases kind R pp.pos ne (i := j) (by rw [hi]; simp) with v | ⟨f,r⟩
  · exact Full.no_full_counts pp lo n ⟨_,_,w.1,v.1⟩ ⟨_,_,w.2,v.2⟩ dv
  · apply one_short pp lo n f w.1 w.2
    intro t
    rw [r.1,r.2.1,Nat.add_comm]
    exact dv t
  · apply one_short pp lo n e v.1 v.2
    intro t
    rw [l.1,l.2.1]
    exact dv t
  have joined := join e f (by omega) (fun t => by rw [l.1,l.2.1,r.1,r.2.1]; exact dv t)
  exact obstruction lo n joined (separated joined lo l r diff)
    (separated (turn_join joined) lo l.turning r.turning (fun z => diff (Prod.swap_injective z)))

theorem no_single (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (h : Slots.Divisible R S a b) (ne : d ≠ 0)
    (one : (edges a d).card = 1) (other : (edges b d).card = 0) : False := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  have eq : gap a i.1 i.2 = d := mem.mp (show i ∈ edges a d by simp [hi])
  apply h.no_isolated (by omega) (end_coprime n).1 i.1 i.2
  refine ⟨by rwa [eq],?_,?_⟩
  · intro j k e
    rw [eq] at e
    have u := (mem (i := (j,k))).mpr e
    rw [hi,mem_singleton] at u
    exact ⟨congrArg Prod.fst u,congrArg Prod.snd u⟩
  intro j k e
  rw [eq] at e
  have u := (mem (i := (j,k))).mpr e
  rw [card_eq_zero.mp other] at u
  exact notMem_empty _ u

/-- Each nonzero height difference occurs on at least three ordered block pairs. -/
theorem three (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (x : Two a) (y : Two b) (h : Slots.Divisible R S a b) (ne : d ≠ 0) :
    (edges a d).card + (edges b d).card = 0 ∨ 3 ≤ (edges a d).card + (edges b d).card := by
  have h1 : ¬ ((edges a d).card = 1 ∧ (edges b d).card = 0) :=
    fun e => no_single lo n h ne e.1 e.2
  have h2 : ¬ ((edges a d).card = 2 ∧ (edges b d).card = 0) :=
    fun e => no_same pp lo n h ne e.1 e.2
  have h3 : ¬ ((edges a d).card = 0 ∧ (edges b d).card = 1) :=
    fun e => no_single lo n h.swap ne e.2 e.1
  have h4 : ¬ ((edges a d).card = 0 ∧ (edges b d).card = 2) :=
    fun e => no_same pp lo n h.swap ne e.2 e.1
  have h5 : ¬ ((edges a d).card = 1 ∧ (edges b d).card = 1) :=
    fun e => no_two pp lo n x y h ne e.1 e.2
  omega

end Balanced

end ConductorDescent.Interval.Peak
