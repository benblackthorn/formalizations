module

public import ConductorDescent.Interval.Peak.Distances

/-!
# A repeated difference in a list of four or of eight
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

open Boundary

namespace Balanced

variable {a b : Fin 3 → ℤ} {x y z u v w d r s t : ℤ}
  {R S : Slots p (Fin 3) G} {L : List ℤ}

/-- Every positive distance that occurs has multiplicity at least three. -/
@[expose] def Rich (L : List ℤ) : Prop :=
  ∀ {d : ℤ}, 0 < d → d ∈ L → 3 ≤ L.count d

theorem Rich.flip {A B : List ℤ} (h : Rich (A ++ B)) : Rich (B ++ A) := by
  intro d hd m
  rw [List.count_append,add_comm,← List.count_append]
  apply h hd
  simpa [or_comm] using m

private theorem atMostTwo (L : List ℤ) (n : r ≠ s) :
    L.count r + L.count s ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    split_ifs <;> omega

private theorem atMostThree (L : List ℤ) (n : r ≠ s) (l : r ≠ t) (m : s ≠ t) :
    L.count r + L.count s + L.count t ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.count_cons,List.length_cons,beq_iff_eq]
    split_ifs <;> omega

theorem Rich.four (h : Rich L) (size : L.length = 4)
    (hp : 0 < r) (hq : 0 < s) (hr : r ∈ L) (hs : s ∈ L) : r = s := by
  by_contra ne
  have := atMostTwo L ne
  have := h hp hr
  have := h hq hs
  omega

theorem Rich.eight (h : Rich L) (size : L.length = 8)
    (hp : 0 < r) (hq : 0 < s) (ht : 0 < t) (hr : r ∈ L) (hs : s ∈ L) (hw : t ∈ L) :
    r = s ∨ r = t ∨ s = t := by
  by_contra! ne
  have := atMostThree L ne.1 ne.2.1 ne.2.2
  have := h hp hr
  have := h hq hs
  have := h ht hw
  omega

theorem Normal.even (m : Normal a x y z) (h : d ∈ ev x y z) : Even d := by
  simp [ev] at h
  rcases h with rfl|rfl
  · exact m.third
  exact m.second.sub_odd m.first

theorem Normal.odd (m : Normal a x y z) (h : d ∈ od x y z) : Odd d := by
  have absodd {i : ℤ} (k : Odd i) : Odd |i| := by
    rcases le_total 0 i with e|e
    · rwa [abs_of_nonneg e]
    rwa [abs_of_nonpos e,odd_neg]
  simp [od] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact absodd m.first
  · exact absodd m.second
  · exact absodd (m.first.sub_even m.third)
  exact absodd (m.second.sub_even m.third)

theorem rich (pp : p.Prime) (lo : 11 ≤ p) (n : Fintype.card G = 4*p-1)
    (l : Two a) (r : Two b) (h : Slots.Divisible R S a b)
    (f : Normal a x y z) (g : Normal b u v w) :
    Rich (ev x y z ++ ev u v w) ∧ Rich (od x y z ++ od u v w) := by
  have all {d : ℤ} (hd : 0 < d) :
      let cnt := (ev x y z ++ ev u v w).count d + (od x y z ++ od u v w).count d
      cnt = 0 ∨ 3 ≤ cnt := by
    have e := three pp lo n l r h hd.ne'
    rw [f.count hd,g.count hd] at e
    simp only [List.count_append]
    omega
  constructor
  · intro d hd mem
    have even := (List.mem_append.mp mem).elim f.even g.even
    have zero : d ∉ od x y z ++ od u v w :=
      fun m => Int.not_odd_iff_even.mpr even ((List.mem_append.mp m).elim f.odd g.odd)
    have := List.count_pos_iff.mpr mem
    have := List.count_eq_zero_of_not_mem zero
    have := all hd
    omega
  intro d hd mem
  have odd := (List.mem_append.mp mem).elim f.odd g.odd
  have zero : d ∉ ev x y z ++ ev u v w :=
    fun m => Int.not_odd_iff_even.mpr ((List.mem_append.mp m).elim f.even g.even) odd
  have := List.count_pos_iff.mpr mem
  have := List.count_eq_zero_of_not_mem zero
  have := all hd
  omega

end Balanced

end ConductorDescent.Interval.Peak
