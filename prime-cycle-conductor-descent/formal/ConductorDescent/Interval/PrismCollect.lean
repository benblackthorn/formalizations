module

public import ConductorDescent.Interval.PrismTrace

/-!
# A denominator-free trace test

Multiply the running sum by the next coefficient. The
accumulated product multiplies its new summand.
The zero-frequency term is supplied separately.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- One step in the product and weighted sum. -/
@[expose]
def step (w p : R × R) : R × R := (w.1 * p.1, w.1 * p.2 + w.2 * p.1)

/-- Product and weighted sum over matching frequency lists. -/
@[expose]
def accumulate (w : R × R → R × R → R × R) : List (R × R) → List (R × R) → R × R
  | a::as,b::bs => step (w a b) (accumulate w as bs)
  | _,_ => (1,0)

/-- The six nontrivial colour frequencies. -/
@[expose]
def indices : List (Fin 7) := [1,2,3,4,5,6]

/-- A spectrum with its zero-frequency power listed separately. -/
abbrev Spectrum := R × List (R × R)

/-- Separate the zero-frequency power from the remaining pairs. -/
@[expose]
def spectrum (f : Fin 7 → R × R) : Spectrum :=
  (power (f 0), indices.map f)

/-- An energy from seven through twenty-five in increments of three is necessary. -/
@[expose]
def passes (a b : Spectrum) : Bool :=
  let p := accumulate weights a.2 b.2
  (List.range 7).any fun k => decide (p.2 + p.1*a.1 = p.1 * (7 * ↑(7 + 3*k)))

theorem accumulate_eq (w : R × R → R × R → R × R) (a b : Fin 7 → R × R)
    (x : Fin 7 → R) (l : List (Fin 7))
    (eq : ∀ j ∈ l, (w (a j) (b j)).1 * x j = (w (a j) (b j)).2) :
    let p := accumulate w (l.map a) (l.map b)
    p.2 = p.1 * (l.map x).sum := by
  induction l with
  | nil => simp [accumulate]
  | cons j l ih =>
    have h := ih fun i m => eq i (List.mem_cons_of_mem _ m)
    have t := eq j (List.mem_cons_self ..)
    simp only [List.map_cons, accumulate, step, List.sum_cons]
    dsimp only at h
    rw [h, ← t]
    ring

theorem sum_indices (x : Fin 7 → R) : (indices.map x).sum + x 0 = ∑ j, x j := by
  simp only [indices, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero]
  rw [add_comm]
  rfl

theorem necessary {A B : Grid} {D E : Strip} {p : Shape} (h : Diagram A B D E p)
    (a : Sparse (counts p.1 1)) (b : Sparse (counts p.2 1))
    (i : Fin 7) (ii : i = 0 ∨ i = 1)
    (e : ∃ k : ℕ, k < 7 ∧ energy A (1-i) = ↑(7 + 3*k)) :
    passes (spectrum (entry A i)) (spectrum (entry B i)) = true := by
  obtain ⟨k,hk,v⟩ := e
  have eq := accumulate_eq weights (entry A i) (entry B i)
    (fun j => power (entry A (1-i) j)) indices
    (fun j m => weights_eq h a b i j ii fun z => by subst j; exact (by decide : 0 ∉ indices) m)
  have z : power (entry A i 0) = power (entry A (1-i) 0) := by
    rcases ii with rfl | rfl
    · exact origin h.left a
    exact (origin h.left a).symm
  refine List.any_eq_true.mpr ⟨k, List.mem_range.mpr hk, decide_eq_true ?_⟩
  dsimp only [spectrum] at eq ⊢
  rw [eq, z, ← mul_add, sum_indices, parseval, v]

end ConductorDescent.Interval.Prism
