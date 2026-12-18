module

public import ConductorDescent.Interval.NineSixColumns
import ConductorDescent.Interval.NineSixTest
import ConductorDescent.SmallNorm.UniqueEdge

/-!
# Two marked incidences cannot form an entire bin

Each incidence has one punctured slot and one full slot.
The endpoints may be oriented independently. No assumptions
on intersections between the four sets are needed.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {S T U V : Finset G}

/-- One six-site and one seven-site endpoint. -/
@[expose]
def Punctured (S T : Finset G) : Prop :=
  (S.card = 6 ∧ T.card = 7) ∨ (T.card = 6 ∧ S.card = 7)

omit [Fintype G] [Group G] in
theorem Punctured.total (h : Punctured S T) : S.card * T.card = 42 := by
  rcases h with ⟨a, b⟩ | ⟨b, a⟩ <;> rw [a, b]

omit [Fintype G] in
theorem Punctured.cap (h : Punctured S T) (x : G) : cuts S T x ≤ 6 := by
  have small := SmallNorm.cuts_sizes S T x
  unfold Punctured at h
  omega

omit [Fintype G] in
private theorem tableSix (π : G →* Three) {S : Finset G} (size : S.card = 6) :
    table π S 0 ∈ six := by
  apply marked_mem
  have h := sum_population π S
  rw [three_sum, size] at h
  exact h

private theorem legalSix {x y : Profile} (ok : pairSix x y)
    (mass : x.1.1 + x.2.1.1 + x.2.2.1 = 42)
    (other : y.1.1 + y.2.1.1 + y.2.2.1 = 42) :
    admissibleSix x ∧ admissibleSix y := by
  simp only [pairSix, paired, Bool.and_eq_true, decide_eq_true_eq] at ok
  have low (a : Triple) : a.2.1 ≤ minSix a := le_max_left _ _
  simp only [admissibleSix, decide_eq_true_eq]
  have := low x.1
  have := low x.2.1
  have := low x.2.2
  have := low y.1
  have := low y.2.1
  have := low y.2.2
  omega

theorem no_marked (n : Fintype.card G = 27) (left : Punctured S T)
    (right : Punctured U V) (dv : ∀ x, 7 ∣ cuts S T x + cuts U V x) : False := by
  obtain ⟨π, onto⟩ := third n
  have cap (x) : cuts S T x + cuts U V x < 14 := by
    have := left.cap x
    have := right.cap x
    omega
  let a := profile (table π S 0) (table π T 0)
  let b := profile (table π U 0) (table π V 0)
  have ok : pairSix a b := by
    unfold a b
    rw [read_profile, read_profile, pairSix]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨columnSix n onto dv cap 0, columnSix n onto dv cap 1⟩,
      columnSix n onto dv cap 2⟩
  have allowed := legalSix ok (by
    unfold a
    rw [read_profile]
    exact (read_total π S T).trans left.total) (by
    unfold b
    rw [read_profile]
    exact (read_total π U V).trans right.total)
  have mem {X Y : Finset G} (p : Punctured X Y)
      (valid : admissibleSix (profile (table π X 0) (table π Y 0))) :
      profile (table π X 0) (table π Y 0) ∈ small := by
    refine admitSix ?_ valid
    rcases p with ⟨s, t⟩ | ⟨t, s⟩
    · exact .inl ⟨tableSix π s, table_mem π t⟩
    exact .inr ⟨tableSix π t, table_mem π s⟩
  exact Bool.false_ne_true ((rejectSix (mem left allowed.1) (mem right allowed.2)).symm.trans ok)

end ConductorDescent.Interval.Nine
