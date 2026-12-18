module

public import ConductorDescent.Census24.OddRedirect

/-!
# Covering every normalized palette

Each number gives either a checkable change of scale into the
retained list or a checkable sign obstruction. Read the
instructions from consecutive groups of sixty-four bits.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

/-- The nonzero magnitudes in a normalized palette. -/
abbrev Palette := List ℕ

/-- Even instructions give a multiplier and odd ones encode signs. -/
@[expose]
def route (q : ℕ) (rs : List Palette) (p : Palette) (n : ℕ) : Bool :=
  if n % 2 == 0 then
    let d := n/2
    Nat.blt 0 d && Nat.blt d q && rs.contains (change q d p)
  else blocks q (n/2) p

/-- One instruction for each palette under consideration. -/
@[expose]
def screen (q : ℕ) (rs : List Palette) : List Palette → ℕ → Bool
  | [], _ => true
  | p::ps, k => route q rs p (k &&& (2^64-1)) && screen q rs ps (k >>> 64)

variable {q : ℕ} [Fact q.Prime] {rs ps : List Palette} {p : Palette} {n : ℕ} {ns : ℕ}

private theorem follows (hq : q.Coprime 5) (hc : Criterion 2)
    (h : route q rs p n = true) (hu : Uses q p) : ∃ r ∈ rs, Uses q r := by
  unfold route at h
  split at h
  · simp only [Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem] at h
    exact ⟨_,h.2,hu.change hq h.1.2 h.1.1⟩
  exact (blocked hq hc h hu).elim

theorem retained (hq : q.Coprime 5) (hc : Criterion 2) (h : screen q rs ps ns = true)
    (hr : ∀ r ∈ rs, ¬Uses q r) : ∀ p ∈ ps, ¬Uses q p := by
  induction ps generalizing ns with
  | nil => simp
  | cons p ps ih =>
    rw [screen, Bool.and_eq_true] at h
    refine List.forall_mem_cons.mpr ⟨fun hu => ?_,ih h.2⟩
    obtain ⟨r,hm,he⟩ := follows hq hc h.1 hu
    exact hr r hm he

theorem pure_of_screen (hq : q.Coprime 5) (hn : 2 < q) (hc : Criterion 2)
    (h : screen q rs (palettes q) ns = true) (hr : ∀ r ∈ rs, ¬Uses q r) :
    PureAt q :=
  pure_of_palettes hq hn (retained hq hc h hr)

end ConductorDescent.Census24.OddLabels
