module

public import ConductorDescent.Interval.DigitsPosition
public import ConductorDescent.Interval.DigitsClock
public import ConductorDescent.Interval.DigitsFrame

/-!
# Two incident marked slots on the three-point quotient

The first moment synchronizes positions colour by colour.
It gives reflection for like signs and translation for
opposed signs.
-/

public section

namespace ConductorDescent.Interval.Digits

universe u v

open Boundary Finset
open scoped Classical

/-- Full table on the order-three quotient. -/
abbrev Grid := Nine.Three → Fin 49 → ℕ

/-- Table obtained by forgetting colour within each grade. -/
abbrev Strip := Nine.Three → Fin 7 → ℕ

/-- Both full rows satisfy the same first-moment law. -/
@[expose]
def Timed (A B : Grid) : Prop :=
  ∀ j k, grade j = grade k → clock A j + clock B j = clock A k + clock B k

/-- Move a population by a reflection or a translation on three points. -/
@[expose]
def Linked (D E : Strip) (i j : Fin 7) (rev : Bool) : Prop :=
  ∃ s : Fin 3, ∀ y : Nine.Three,
    D y i = E (Multiplicative.ofAdd (s - if rev then y.toAdd else -y.toAdd)) j

variable {A B : Grid} {D E : Strip} {m r : Fin 7 → ℕ} {i : Fin 7}

theorem Timed.swap (t : Timed A B) : Timed B A :=
  fun j k e => by rw [add_comm, t j k e, add_comm]

theorem Frame.colour (a : Frame 9 m A D) (ne : i ≠ 0) {j} (eq : grade j = i) :
    (∑ y, A y j) = m i := by
  have z : j ≠ 0 := fun e => ne (eq.symm.trans (e ▸ rfl))
  simpa only [eq, ite_eq_right z, add_zero] using a.full j

theorem Frame.opposed (a : Frame 9 m A D) (ne : i ≠ 0) (y) :
    D y (-i) = ∑ c, A y (-join i c) := by
  rw [a.fold, ← Equiv.sum_comp (Equiv.subLeft (-1 : Fin 7))]
  refine sum_congr rfl fun c _ => congrArg (A y) ?_
  exact (by decide +kernel :
    ∀ d : Fin 7, d ≠ 0 → ∀ c, join (-d) (-1 - c) = -join d c) i ne c

private theorem opposite (i c : Fin 7) : grade (-join i c) = -i := by
  rw [grade_neg, grade_join]

private theorem fixed (t : Timed A B) (i : Fin 7) :
    ∃ s : Fin 3, ∀ c, (angle (fun y => A y (join i c)) - angle (fun y => A y (-join i c))) +
      (angle (fun y => B y (join i c)) - angle (fun y => B y (-join i c))) = s :=
  ⟨_, fun c => t (join i c) (join i 0) (by rw [grade_join, grade_join])⟩

theorem Timed.doubled (t : Timed A B) (a : Frame 9 m A D) (b : Frame 9 r B E)
    (ne : i ≠ 0) (l : m i = 2) (z : m (-i) = 0) (w : r i = 0) (v : r (-i) = 0) :
    Linked D D i i true := by
  obtain ⟨s, eq⟩ := fixed t i
  refine ⟨s, fun y => ?_⟩
  rw [a.fold, a.fold]
  refine sum_congr rfl fun c _ => ?_
  have e := eq c
  rw [angle_none ((a.colour (neg_ne_zero.mpr ne) (opposite i c)).trans z),
    angle_none ((b.colour ne (grade_join i c)).trans w),
    angle_none ((b.colour (neg_ne_zero.mpr ne) (opposite i c)).trans v),
    sub_zero, sub_zero, add_zero] at e
  rw [← e]
  exact angle_pair ((a.colour ne (grade_join i c)).trans l) y

private theorem link {f g : Nine.Three → ℕ} {s : Fin 3} {rev : Bool}
    (l : ∑ y, f y = 1) (r : ∑ y, g y = 1)
    (eq : angle f + (if rev then angle g else -angle g) = s) (y : Nine.Three) :
    f y = g (Multiplicative.ofAdd ((if rev then s else -s) -
      if rev then y.toAdd else -y.toAdd)) := by
  rw [angle_one l, angle_one r]
  exact (by decide +kernel :
    ∀ (u v s : Fin 3) (e : Bool) (z : Nine.Three),
    u + (if e then v else -v) = s → (if z.toAdd = u then 1 else 0 : ℕ) =
      if Multiplicative.toAdd (Multiplicative.ofAdd ((if e then s else -s) -
        if e then z.toAdd else -z.toAdd)) = v then 1 else 0) _ _ _ _ _ eq

theorem Timed.together (t : Timed A B) (a : Frame 9 m A D) (b : Frame 9 r B E)
    (ne : i ≠ 0) (l : m i = 1) (z : m (-i) = 0) (w : r i = 1) (v : r (-i) = 0) :
    Linked D E i i true := by
  obtain ⟨s, eq⟩ := fixed t i
  refine ⟨s, fun y => ?_⟩
  rw [a.fold, b.fold]
  refine sum_congr rfl fun c _ => ?_
  have e := eq c
  rw [angle_none ((a.colour (neg_ne_zero.mpr ne) (opposite i c)).trans z),
    angle_none ((b.colour (neg_ne_zero.mpr ne) (opposite i c)).trans v), sub_zero, sub_zero] at e
  exact link (rev := true) ((a.colour ne (grade_join i c)).trans l)
    ((b.colour ne (grade_join i c)).trans w) e y

theorem Timed.separate (t : Timed A B) (a : Frame 9 m A D) (b : Frame 9 r B E)
    (ne : i ≠ 0) (l : m i = 1) (z : m (-i) = 0) (w : r i = 0) (v : r (-i) = 1) :
    Linked D E i (-i) false := by
  obtain ⟨s, eq⟩ := fixed t i
  refine ⟨-s, fun y => ?_⟩
  rw [a.fold, b.opposed ne]
  refine sum_congr rfl fun c _ => ?_
  have e := eq c
  rw [angle_none ((a.colour (neg_ne_zero.mpr ne) (opposite i c)).trans z),
    angle_none ((b.colour ne (grade_join i c)).trans w), sub_zero, zero_sub] at e
  exact link (rev := false) ((a.colour ne (grade_join i c)).trans l)
    ((b.colour (neg_ne_zero.mpr ne) (opposite i c)).trans v) e y

theorem Timed.across (t : Timed A B) (a : Frame 9 m A D) (b : Frame 9 r B E)
    (ne : i ≠ 0) (l : m i = 1) (z : m (-i) = 1) (w : r i = 0) (v : r (-i) = 0) :
    Linked D D i (-i) false := by
  obtain ⟨s, eq⟩ := fixed t i
  refine ⟨-s, fun y => ?_⟩
  rw [a.fold, a.opposed ne]
  refine sum_congr rfl fun c _ => ?_
  have e := eq c
  rw [angle_none ((b.colour ne (grade_join i c)).trans w),
    angle_none ((b.colour (neg_ne_zero.mpr ne) (opposite i c)).trans v),
    sub_zero, add_zero, sub_eq_add_neg] at e
  exact link (rev := false) ((a.colour ne (grade_join i c)).trans l)
    ((a.colour (neg_ne_zero.mpr ne) (opposite i c)).trans z) e y

end ConductorDescent.Interval.Digits
