module

public import ConductorDescent.Interval.MomentLaws

/-!
# Singleton positions as words on the three fibres

At each colour of a singleton grade, record its fibre
and its contributions to the two moments. At grade zero
the missing mark is skipped.
-/

public section

namespace ConductorDescent.Interval.Moment

universe u v

open Finset Digits Triad

/-- The first and second moment of a single grade. -/
abbrev Data := K × K

/-- The two moments together with the three fibre populations. -/
abbrev Word := Nine.Triple × Data

/-- Add the contributions of two disjoint sets of colours. -/
@[expose]
def merge (x y : Word) : Word :=
  ((x.1.1+y.1.1, x.1.2.1+y.1.2.1, x.1.2.2+y.1.2.2),
    x.2.1+y.2.1, x.2.2+y.2.2)

/-- The contribution of no colours. -/
@[expose]
def blank : Word := ((0,0,0),0,0)

/-- The contribution of a letter at one colour and time. -/
@[expose]
def letter (c : Fin 7) (t : Fin 3) : Word :=
  ((if t = 0 then 1 else 0, if t = 1 then 1 else 0, if t = 2 then 1 else 0),
    time t * chi c, time t * time t * chi c)

/-- Possible entries at one colour. -/
@[expose]
def options (mark : Bool) (c : Fin 7) : List Word :=
  if mark ∧ c = 0 then [blank] else [letter c 0, letter c 1, letter c 2]

/-- All combinations on a list of colours. -/
@[expose]
def words (mark : Bool) : List (Fin 7) → List Word
  | [] => [blank]
  | c :: cs => (options mark c).flatMap fun x => (words mark cs).map (merge x)

/-- All pairs of moments with the prescribed populations. -/
@[expose]
def choices (mark : Bool) (t : Nine.Triple) : List Data :=
  ((words mark [0,1,2,3,4,5,6]).filter fun x => decide (x.1 = t)).map Prod.snd

private def collect (f : Fin 7 → Word) : List (Fin 7) → Word
  | [] => blank
  | c :: cs => merge (f c) (collect f cs)

private theorem collect_mem {f : Fin 7 → Word} {m : Bool}
    (h : ∀ c, f c ∈ options m c) (cs : List (Fin 7)) :
    collect f cs ∈ words m cs := by
  induction cs with
  | nil => exact List.mem_singleton_self _
  | cons c l ih =>
    exact List.mem_flatMap.mpr ⟨_,h c,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

theorem summed {f : Fin 7 → Word} {m : Bool} (h : ∀ c, f c ∈ options m c) :
    (∑ c, (f c).2.1, ∑ c, (f c).2.2) ∈
      choices m (∑ c, (f c).1.1, ∑ c, (f c).1.2.1, ∑ c, (f c).1.2.2) := by
  have s := collect_mem h [0,1,2,3,4,5,6]
  have eq : collect f [0,1,2,3,4,5,6] =
      ((∑ c, (f c).1.1, ∑ c, (f c).1.2.1, ∑ c, (f c).1.2.2),
        ∑ c, (f c).2.1, ∑ c, (f c).2.2) := by
    simp only [collect, merge, blank, Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
    rfl
  rw [eq] at s
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨s,decide_eq_true rfl⟩,rfl⟩

end ConductorDescent.Interval.Moment
