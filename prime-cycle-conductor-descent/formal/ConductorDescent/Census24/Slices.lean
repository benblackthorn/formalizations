module

public import ConductorDescent.Census24.Layers

/-!
# Joining consecutive portions of a layer

The proofs of ordered windows and scalar comparisons can each be
split into short consecutive lists. Bounds for adjacent lists
concatenate without another numerical check.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- A property of the entries of one consecutive interval. -/
@[expose]
def Slice {α : Type} (p : α → Prop) (xs : List α) (i n : ℕ) : Prop :=
  ∀ x ∈ (xs.drop i).take n, p x

/-- A row of scalar comparisons, with one report per parent. -/
@[expose]
def reports (r : ℕ) (l : Layer) : List Estimate → List ℕ → List Report → Bool
  | [], _, _ => true
  | _::_, _, [] => false
  | e::es, ks, q::qs =>
    accepts r l e (ks.headD 0) q && reports r l es ks.tail qs

/-- Conditional bounds for one section of active parents. -/
abbrev Parents (r : ℕ) (l : Layer) (es : List Estimate) := Slice (Reduced r l) es

/-- Empty comparisons for a consecutive list of windows. -/
abbrev Empty (r : ℕ) (l : Layer) := Slice (Windows.Excluded r) l.2.1

/-- Beyond the last layer every child is fully specified. -/
@[expose]
def done : Layer := ([],[],[])

variable {α : Type} {p : α → Prop} {xs : List α} {i n m r : ℕ}
  {l l' : Layer} {es : List Estimate}

theorem Slice.append (h : Slice p xs i n) (k : Slice p xs (i+n) m) :
    Slice p xs i (n+m) := by
  intro x hx
  rw [List.take_add, List.mem_append, List.drop_drop] at hx
  exact hx.elim (h x) (k x)

theorem Slice.finish (h : Slice p xs 0 n) (he : xs.length = n) : ∀ x ∈ xs, p x := by
  unfold Slice at h
  rwa [List.drop_zero, ← he, List.take_length] at h

theorem Slice.singleton {x : α} (h : p (xs.getD i x)) : Slice p xs i 1 := by
  intro y hy
  rw [List.take_one, Option.mem_toList, List.head?_drop] at hy
  rwa [List.getD_eq_getElem?_getD, hy, Option.getD_some] at h

theorem empty_window (hr : Windows.Late r) (b : Windows.Bank)
    (h : Windows.check (l.2.1.getD i []) b r = true) : Empty r l i 1 :=
  Slice.singleton (Windows.verified hr b h)

private theorem reports_ok {ks : List ℕ} {qs : List Report} (hr : Step r)
    (h : reports r l es ks qs = true) : ∀ e ∈ es, Reduced r l e := by
  induction es generalizing ks qs with
  | nil => simp
  | cons e es ih =>
    cases qs with
    | nil => simp [reports] at h
    | cons q qs =>
      rw [reports, Bool.and_eq_true] at h
      exact List.forall_mem_cons.mpr ⟨accepts_bound hr h.1,ih h.2⟩

theorem parents (hr : Step r) (qs : List Report)
    (h : reports r l ((es.drop i).take n) (l.2.2.drop i) qs = true) :
    Parents r l es i n :=
  reports_ok hr h

theorem reduce_parents (h : Parents r l es 0 n) (he : es.length = n)
    (hr : Ready (2*r) l) : Bounds r es :=
  fun e hmem => h.finish he e hmem hr

theorem reduce_layer (h : Parents r l' l.1 0 n) (he : l.1.length = n)
    (hw : Empty r l 0 m) (hm : l.2.1.length = m) (hr : Ready (2*r) l') :
    Ready r l :=
  ⟨reduce_parents h he hr,hw.finish hm⟩

theorem ready_done (r : ℕ) : Ready r done :=
  ⟨Bounds.nil _,by simp [done]⟩

end ConductorDescent.Census24
