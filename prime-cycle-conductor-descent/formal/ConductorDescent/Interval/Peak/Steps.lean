module

public import ConductorDescent.Interval.Peak.OneMark
public import ConductorDescent.Interval.Peak.SwitchCount

/-!
# Differences supplied by one transition from each row
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary Rectangle

namespace Balanced

/-- One of the four slots, with none denoting the mark. -/
abbrev Idx := Option (Fin 3)
/-- An ordered pair of slots in one row. -/
abbrev Step := Idx × Idx

/-- Ordered pairs of slots with signed height difference d. For d > 0
these are the incidences of the distance d. -/
@[expose] def edges (a : Fin 3 → ℤ) (d : ℤ) : Finset Step :=
  univ.filter fun z => gap a z.1 z.2 = d

variable {a b : Fin 3 → ℤ} {d : ℤ} {i j : Step} {e f : Edge p G}
  {R S : Slots p (Fin 3) G}

theorem mem : i ∈ edges a d ↔ gap a i.1 i.2 = d := by simp [edges]

/-- Number of transitions between the specified slots at right lag t. -/
@[expose] noncomputable def count (R : Slots p (Fin 3) G) (i : Step) (t : G) :=
  cuts (R.sites i.1) (R.sites i.2) t

theorem total (R : Slots p (Fin 3) G) (a : Fin 3 → ℤ) (d : ℤ) (t : G) :
    R.terms a d t = ∑ i ∈ edges a d, count R i t := by
  let f (x : G) : Step := (R.slot x,R.slot (x*t))
  have eq (i : Step) :
      count R i t = (univ.filter fun x => f x = i).card := by
    apply congrArg Finset.card
    ext x
    simp [Slots.mem_sites,f,Prod.ext_iff]
  rw [sum_congr rfl (fun i _ => eq i),sum_card_fiberwise_eq_card_filter]
  apply congrArg Finset.card
  ext x
  simp [mem,f]

/-- Both endpoint slots have all p sites. -/
@[expose] def Whole (R : Slots p (Fin 3) G) (i : Step) :=
  (R.sites i.1).card = p ∧ (R.sites i.2).card = p

/-- The edge uses the indicated slots in order and one endpoint is the mark. -/
@[expose] def Shorter (R : Slots p (Fin 3) G) (i : Step) (e : Edge p G) :=
  e.left = R.sites i.1 ∧ e.right = R.sites i.2 ∧ (i.1 = none ∨ i.2 = none)

omit [Group G] in
theorem kind (R : Slots p (Fin 3) G) (hp : 0 < p) (ne : d ≠ 0)
    (hi : i ∈ edges a d) : Whole R i ∨ ∃ e, Shorter R i e := by
  have l := R.card_sites hp i.1
  have r := R.card_sites hp i.2
  have h := mem.mp hi
  by_cases u : i.1 = none
  · have v : i.2 ≠ none := by
      intro v
      rw [u,v,gap,sub_self] at h
      exact ne h.symm
    exact .inr ⟨⟨R.sites i.1,R.sites i.2,
      .inr ⟨by simpa [v] using r,by simpa [u] using l⟩⟩,rfl,rfl,.inl u⟩
  by_cases v : i.2 = none
  · exact .inr ⟨⟨R.sites i.1,R.sites i.2,
      .inl ⟨by simpa [u] using l,by simpa [v] using r⟩⟩,rfl,rfl,.inr v⟩
  exact .inl ⟨by simpa [u] using l,by simpa [v] using r⟩

omit [Group G] in
theorem Shorter.unique (h : Shorter R i e) (o : Two a) (ne : d ≠ 0)
    (eq : edges a d = {i}) : End R a d e := by
  have one (j k : Idx) : gap a j k = d ↔ (j,k) = i := by
    rw [← mem (i := (j,k)),eq,mem_singleton]
  have hi : gap a i.1 i.2 = d := (one _ _).mpr rfl
  rcases i with ⟨_|k,_|k'⟩
  · exact False.elim (ne (hi.symm.trans (sub_self _)))
  · change 0 - a k' = d at hi
    refine ⟨o,k',?_,by rw [← hi,zero_sub,odd_neg],.inl ⟨h.1,h.2.1⟩⟩
    intro j hj
    exact Option.some.inj (Prod.mk.inj ((one none (some j)).mp (by simpa [gap,hj] using hi))).2
  · change a k - 0 = d at hi
    refine ⟨o,k,?_,by rw [← hi,sub_zero],.inr ⟨h.1,h.2.1⟩⟩
    intro j hj
    exact Option.some.inj (Prod.mk.inj ((one (some j) none).mp (by simpa [gap,hj] using hi))).1
  exact False.elim (by simpa using h.2.2)

theorem no_two (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (x : Two a) (y : Two b) (h : Slots.Divisible R S a b) (ne : d ≠ 0)
    (one : (edges a d).card = 1) (other : (edges b d).card = 1) : False := by
  obtain ⟨i,hi⟩ := card_eq_one.mp one
  obtain ⟨j,hj⟩ := card_eq_one.mp other
  have dv (t : G) : p ∣ count R i t + count S j t := by
    have e := h d ne t
    rwa [total,total,hi,hj,sum_singleton,sum_singleton] at e
  rcases kind R pp.pos ne (i := i) (hi ▸ mem_singleton_self i) with w | ⟨e,l,r,m⟩ <;>
    rcases kind S pp.pos ne (i := j) (hj ▸ mem_singleton_self j) with v | ⟨f,q,z,u⟩
  · exact Full.no_full_counts pp lo n ⟨_,_,w.1,v.1⟩ ⟨_,_,w.2,v.2⟩ dv
  · apply one_short pp lo n f w.1 w.2
    intro t
    rw [q,z,Nat.add_comm]
    exact dv t
  · apply one_short pp lo n e v.1 v.2
    intro t
    rw [l,r]
    exact dv t
  have m₁ := Shorter.unique (e := e) (R := R) ⟨l,r,m⟩ x ne hi
  have m₂ := Shorter.unique (e := f) (R := S) ⟨q,z,u⟩ y ne hj
  have joined := join e f (by omega) (fun t => by rw [l,r,q,z]; exact dv t)
  exact obstruction lo n joined (protect pp lo n m₁ m₂ joined h)
    (protect pp lo n m₁.reverse m₂.reverse (turn_join joined) h)

end Balanced

end ConductorDescent.Interval.Peak
