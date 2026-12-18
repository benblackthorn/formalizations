module

public import ConductorDescent.Census24.Storage

/-!
# A packed sequence with adjacent comparisons

Each nonempty packet stores its length minus one and its entries
in decreasing order of significance. The boundary comparison
joins the last entry of a packet to the first of its successor.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

/-- Each packet gives its last index and a string of 32-bit entries. -/
abbrev Packets := List (ℕ × ℕ)

/-- The tests applied to an entry and a consecutive pair. -/
structure Rule where
  /-- The validity test applied to each unpacked 32-bit entry. -/
  good : ℕ → Bool
  /-- The comparison of consecutive entries, including pairs across packet boundaries. -/
  rises : ℕ → ℕ → Bool

/-- A packet ending at its least significant entry. -/
@[expose]
def unpack (t : ℕ) : ℕ → List ℕ
  | 0 => [fetch 32 t 0]
  | j+1 => fetch 32 t (j+1) :: unpack t j

/-- All entries, in order. -/
@[expose]
def sequence (ps : Packets) := ps.flatMap fun p => unpack p.2 p.1

/-- Number of entries across all packets. -/
@[expose]
def volume : Packets → ℕ
  | [] => 0
  | p::ps => Nat.add (p.1+1) (volume ps)

/-- Internal comparisons in one packet. -/
@[expose]
def scan (r : Rule) (t : ℕ) : ℕ → Bool
  | 0 => r.good (fetch 32 t 0)
  | j+1 =>
    let x := fetch 32 t (j+1)
    r.good x && r.rises x (fetch 32 t j) && scan r t j

/-- Boundary comparison with the next packet, if there is one. -/
@[expose]
def boundary (r : Rule) (t : ℕ) : Packets → Bool
  | [] => true
  | q::_ => r.rises (fetch 32 t 0) (fetch 32 q.2 q.1)

/-- Check every packet and boundary. -/
@[expose]
def passes (r : Rule) : Packets → Bool
  | [] => true
  | p::ps => scan r p.2 p.1 && boundary r p.2 ps && passes r ps

theorem length_sequence (ps : Packets) : (sequence ps).length = volume ps := by
  have size (t j : ℕ) : (unpack t j).length = j+1 := by
    induction j <;> simp_all only [unpack, List.length_cons, List.length_nil]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (unpack p.2 p.1 ++ sequence ps).length = _
    rw [List.length_append, size, ih]
    rfl

private theorem first (t j : ℕ) : (unpack t j).head? = some (fetch 32 t j) := by
  cases j <;> rfl

private theorem last (t j : ℕ) : (unpack t j).getLast? = some (fetch 32 t 0) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [unpack, List.getLast?_cons, ih]

variable {r : Rule}

private theorem internal {t j : ℕ} (h : scan r t j = true) :
    (∀ x ∈ unpack t j, r.good x = true) ∧
    (unpack t j).IsChain (fun x y => r.rises x y = true) := by
  induction j with
  | zero => simp [unpack, scan] at h ⊢; exact h
  | succ j ih =>
    simp only [scan, Bool.and_eq_true] at h
    obtain ⟨ok,ord⟩ := ih h.2
    rw [unpack]
    refine ⟨List.forall_mem_cons.mpr ⟨h.1.1,ok⟩,?_⟩
    cases j <;> exact List.IsChain.cons_cons h.1.2 ord

theorem passes_ok {ps : Packets} (h : passes r ps = true) :
    (∀ x ∈ sequence ps, r.good x = true) ∧
    (sequence ps).IsChain (fun x y => r.rises x y = true) := by
  induction ps with
  | nil => simp [sequence]
  | cons p ps ih =>
    simp only [passes, Bool.and_eq_true] at h
    obtain ⟨ok₁,ord₁⟩ := internal h.1.1
    obtain ⟨ok₂,ord₂⟩ := ih h.2
    change (∀ x ∈ unpack p.2 p.1 ++ sequence ps, _) ∧
      (unpack p.2 p.1 ++ sequence ps).IsChain _
    refine ⟨?_,ord₁.append ord₂ ?_⟩
    · intro x hx
      exact (List.mem_append.mp hx).elim (ok₁ x) (ok₂ x)
    cases ps with
    | nil => simp [sequence]
    | cons q ps =>
      change ∀ x ∈ (unpack p.2 p.1).getLast?, ∀ y ∈
        (unpack q.2 q.1 ++ sequence ps).head?, r.rises x y = true
      simp only [last, List.head?_append, first, Option.some_or, Option.mem_def,
        Option.some.injEq, forall_eq']
      exact h.1.2

end ConductorDescent.Census24
