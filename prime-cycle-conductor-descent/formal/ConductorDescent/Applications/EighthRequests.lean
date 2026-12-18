module

public import ConductorDescent.Applications.EighthColumns
public import ConductorDescent.Applications.EighthHistogram
import ConductorDescent.Applications.EighthFilters
public import ConductorDescent.Applications.QuarterPairs

/-!
# Discharging requests from the quarter comparisons

The second row may have the two odd columns interchanged.
Read this orientation before combining the eight pool numbers.
A missing entry is rejected. Sort the remaining numbers to
find the verified comparison that excludes the request.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

open Quarter Panels Pentagon.Positive

/-- Read one type index, forcing the mask and parent before the lookup. -/
@[expose]
noncomputable def index (x j a : ℕ) (b : Bool) :=
  Scalar.atIndex (fun y => Scalar.atIndex (fun c => rank (histogram y j c b)) a) x

/-- The four entries of a row, including an optional odd-column exchange. -/
@[expose]
noncomputable def rowTypes (x a b : ℕ) (t : Bool) :=
  [index x 0 a true, index x 1 b (!t), index x 0 a false, index x 1 b t]

theorem rowTypes_eq (x a b : ℕ) (t : Bool) :
    rowTypes x a b t = types (change false t (build x a b)) := by
  simp only [rowTypes, index, Scalar.atIndex_eq, ← encode_part, types]
  cases t <;> rfl

/-- Read the eight pool numbers from an oriented pair. -/
@[expose]
noncomputable def read (g : Group) (r : Request) :=
  rowTypes (source g r.1) (first r.1) (second r.1) false ++
    rowTypes (source g r.2.1) (first r.2.1) (second r.2.1) r.2.2

theorem read_eq (g : Group) (r : Request) :
    read g r = types (frame g r.1) ++ types (change false r.2.2 (frame g r.2.1)) := by
  rw [read, rowTypes_eq, rowTypes_eq]
  rfl

/-- Insert a pool number before the first entry at least as large. -/
@[expose]
def enter (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | i :: is => if x ≤ i then x :: i :: is else i :: enter x is

/-- The nondecreasing order of the eight types. -/
@[expose]
def sorted : List ℕ → List ℕ
  | [] => []
  | i :: is => enter i (sorted is)

private theorem entered (x : ℕ) (xs : List ℕ) : (enter x xs).Perm (x :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons i is ih =>
    rw [enter]
    split
    · exact List.Perm.refl _
    exact (List.Perm.cons i ih).trans (List.Perm.swap x i is)

theorem rearranged (xs : List ℕ) : (sorted xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons i is ih => exact (entered i _).trans (List.Perm.cons i ih)

/-- The types all occur and admit one of the checked splits. -/
@[expose]
def covered (xs : List ℕ) :=
  !(xs.contains 0) && partitions.any fun s => sorted xs == sorted (s.1 ++ s.2)

theorem no_sum {xs : List ℕ} (hc : covered xs = true) :
    ¬ Attains xs (target : Value) := by
  intro h
  rw [covered, Bool.and_eq_true, List.any_eq_true] at hc
  obtain ⟨s,hs,he⟩ := hc.2
  have hp : (sorted xs).Perm xs := rearranged _
  rw [beq_iff_eq.mp he] at hp
  exact impossible hs (h.permute (hp.symm.trans (rearranged _)))

theorem settle {g : Group} {rs : List Request}
    (h : (rs.all fun r => covered (read g r)) = true) : Settled g rs := by
  intro r hr he
  have hc := List.all_eq_true.mp h r hr
  rw [read_eq] at hc
  apply no_sum hc
  refine necessary he ?_
  rw [covered, Bool.and_eq_true] at hc
  simpa using hc.1

end ConductorDescent.Pentagon.Eighth
