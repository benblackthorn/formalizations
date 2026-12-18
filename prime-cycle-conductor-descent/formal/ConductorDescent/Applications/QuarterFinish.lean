module

public import ConductorDescent.Applications.QuarterAdmission
public import ConductorDescent.Applications.QuarterRelative
public import ConductorDescent.Applications.ScalarCover

/-!
# Reducing each panel to its scalar comparisons

An extending pair would yield two admitted records, one
on each side, at the same real score. For those records
the inventory condition still holds, and one relative
orientation has to pass the skew comparison.
-/

public section

namespace ConductorDescent.Pentagon.Quarter

open Panels Pentagon.Positive

/-- The parity parent decoded from a record. -/
@[expose]
def source (g : Group) (r : ℕ) := host g (place r)

/-- The four columns with the original mask orientations. -/
@[expose]
noncomputable def frame (g : Group) (r : ℕ) := build (source g r) (first r) (second r)

/-- The skew comparison value of one record. -/
@[expose]
noncomputable def skew (g : Group) (r : ℕ) := skewValue (source g r) (first r) (second r)

/-- No extending pair for records which pass the additional tests. -/
@[expose]
def Cleared (g : Group) (r s : ℕ) : Prop :=
  passes (source g r) (source g s) = true → ∀ t : Bool,
    skew g r = (if t then skew g s else counter 0 (skew g s)) →
      ¬ Extends (frame g r) (change false t (frame g s))

/-- A represented refinement above a given parity parent. -/
@[expose]
def Refinement (x : ℕ) (F : Frame 5 4) : Prop :=
  ∃ a < 462, ∃ b < 462, ∃ u v, admissible x a b = true ∧ F = change u v (build x a b)

/-- Exclude a represented refinement on either side of a panel. -/
@[expose]
def Shut (g : Group) : Prop :=
  ∀ x ∈ g.1, ∀ y ∈ g.2, passes x y = true →
    ∀ F G, Refinement x F → Refinement y G → ¬ Extends F G

/-- Comparison of one consecutive interval of real scores. -/
@[expose]
def Region (g : Group) (ds : Book) := Scalar.Cover (pivot g) (score g ds) (Cleared g)

variable {g : Group} {ds : Book} {lo hi n : ℕ}

theorem finish (h : Paid g ds) (hc : Region g ds lo hi n) (hn : price ds ≤ n) : Shut g := by
  intro x hx y hy hp F G hf hg hm
  obtain ⟨a,ha,b,hb,u,v,hu,rfl⟩ := hf
  obtain ⟨c,ha',d,hb',u',v',hu',rfl⟩ := hg
  obtain ⟨i,hi,hl,rfl⟩ := h.left hx
  obtain ⟨j,hj,hr,rfl⟩ := h.right hy
  obtain ⟨hs,he⟩ := h.admission hi rfl ha hb hu
  obtain ⟨hs',he'⟩ := h.admission hj rfl ha' hb' hu'
  have hk : score g ds (code i a b) = score g ds (code j c d) := by
    rw [he, he']
    simp only [orient, ite_eq_left hl, ite_eq_right (Nat.not_lt.mpr hr), value_eq]
    exact real_agreement ha hb ha' hb' hm.1.linked
  obtain ⟨S,hS,hU⟩ := h.boundary
  have ht := Scalar.Cover.complete hc ⟨S,hS.trans hn,hU⟩ hs hs'
    (before hl ha hb) (after hr c d) hk
  obtain ⟨t,hg⟩ := relative hm
  obtain ⟨hx,he,ho⟩ := read_code i ha hb
  obtain ⟨hy,he',ho'⟩ := read_code j ha' hb'
  simp only [Cleared, source, frame, skew, hx, hy, he, ho, he', ho'] at ht
  exact ht hp t (skew_agreement hg.1.linked) hg

end ConductorDescent.Pentagon.Quarter
