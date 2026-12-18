module

public import ConductorDescent.Census24.RootEntries

/-!
# Pages of three-column records

All rows with the same first column fit on one page. A page
records its length and a packed integer in short binary chunks.
The check constructs every compatible second column before
comparing the page to the computed integer.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Number of records and binary chunks of the page. -/
abbrev Page := ℕ × List ℕ

/-- Little-endian concatenation of the chunks. -/
@[expose]
def decode : List ℕ → ℕ
  | [] => 0
  | n::ns => Nat.add n (Nat.shiftLeft (decode ns) 4096)

/-- Encode the rows sharing first column x, low record first. -/
@[expose]
def records (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | y::ys => Nat.add (Nat.mod (record x y) (2^180)) (Nat.shiftLeft (records x ys) 180)

/-- Check all pages against all first columns, in order. -/
@[expose]
def pages : List ℕ → List Page → Bool
  | [], [] => true
  | x::xs, p::ps =>
    Nat.beq p.1 (seconds x).length &&
    Nat.beq (decode p.2) (records x (seconds x)) && pages xs ps
  | _, _ => false

/-- Every compatible second column contributes a record on a supplied page. -/
@[expose]
def Presents (xs : List ℕ) (ps : List Page) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ seconds x, ∃ p ∈ ps, ∃ i < p.1,
    fetch 180 (decode p.2) i = record x y % 2^180

variable {x y : ℕ} {xs ys : List ℕ} {ps : List Page}

theorem fetch_records (x : ℕ) (hy : y ∈ ys) :
    ∃ i < ys.length, fetch 180 (records x ys) i = record x y % 2^180 := by
  induction ys with
  | nil => simp at hy
  | cons a ys ih =>
    have hp : 0 < 2^180 := Nat.pow_pos (by decide)
    have lt := Nat.mod_lt (record x a) hp
    have he : records x (a::ys) = record x a % 2^180 + 2^180 * records x ys := by
      change record x a % 2^180 + (records x ys <<< 180) = _
      rw [Nat.shiftLeft_eq, Nat.mul_comm]
    rcases List.mem_cons.mp hy with rfl | hy
    · refine ⟨0,Nat.succ_pos _,?_⟩
      rw [fetch_div, he, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt lt]
    obtain ⟨i,hi,ei⟩ := ih hy
    refine ⟨i+1,Nat.succ_lt_succ hi,?_⟩
    rw [fetch_div, he, pow_succ' (2^180 : ℕ) i, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt lt, Nat.zero_add, ← fetch_div, ei]

theorem presents_of_pages (h : pages xs ps = true) : Presents xs ps := by
  induction xs generalizing ps with
  | nil => simp [Presents]
  | cons a xs ih =>
    cases ps with
    | nil => simp [pages] at h
    | cons p ps =>
      simp only [pages, Bool.and_eq_true, Nat.beq_eq] at h
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx
      · obtain ⟨i,hi,ei⟩ := fetch_records x hy
        refine ⟨p,List.mem_cons_self,i,?_,?_⟩
        · rwa [h.1.1]
        rwa [h.1.2]
      obtain ⟨q,hq,hq'⟩ := ih h.2 x hx y hy
      exact ⟨q,List.mem_cons_of_mem _ hq,hq'⟩

end ConductorDescent.Census24
