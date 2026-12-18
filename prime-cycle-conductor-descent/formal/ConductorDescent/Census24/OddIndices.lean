module

public import ConductorDescent.Census24.OddScreen

/-!
# Using common indices for all palettes of the same size

Index zero means label zero. The two indices 2j+1 and 2j+2
encode the magnitude in position j with either choice of sign.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ} {p : List ℕ} {xs ys : Slots q}

/-- Convert a residue to an index with a sign. -/
@[expose]
def code (p : List ℕ) (x : ZMod q) :=
  if x = 0 then 0 else 2 * p.idxOf (mag x) + if x.val = mag x then 1 else 2

/-- The residue at an index on the given palette. -/
@[expose]
def decode (q : ℕ) (p : List ℕ) (i : ℕ) :=
  if i = 0 then 0 else
    let a := p.getD ((i-1)/2) 0
    if i%2 = 1 then a else q-a

/-- One-based index of the unsigned magnitude, with zero left at zero. -/
@[expose]
def unsigned (i : ℕ) := (i+1)/2

/-- Position of the magnitude, without regard to sign. -/
@[expose]
def slot (p : List ℕ) (m : ℕ) := if m = 0 then 0 else p.idxOf m + 1

theorem unsigned_code (p : List ℕ) (x : ZMod q) :
    unsigned (code p x) = slot p (mag x) := by
  by_cases hx : x = 0
  · simp [hx, unsigned, code, mag, slot]
  simp only [unsigned, code, ite_eq_right hx, slot, ite_eq_right (mag_pos hx).ne']
  split <;> omega

/-- The specified palette contains exactly the nonzero magnitudes. -/
@[expose]
def On (p : List ℕ) (xs ys : Slots q) : Prop :=
  ∀ n, n ∈ p ↔ n ∈ support (xs ++ ys)

theorem On.member {x : ZMod q} (h : On p xs ys) (hx : x ∈ xs) (hn : x ≠ 0) :
    mag x ∈ p :=
  (h _).mpr (mem_support.mpr ⟨(mag_pos hn).ne',_,List.mem_append_left _ hx,rfl⟩)

theorem On.swap (h : On p xs ys) : On p ys xs := by
  intro n
  rw [h, mem_support, mem_support]
  simp only [List.mem_append, or_comm]

theorem On.code_bound {x : ZMod q} (h : On p xs ys) (hx : x ∈ xs) :
    code p x ≤ 2*p.length := by
  by_cases hn : x = 0
  · simp [hn,code]
  have he := List.idxOf_lt_length_of_mem (h.member hx hn)
  rw [code, ite_eq_right hn]
  split <;> omega

theorem On.decode [NeZero q] {x : ZMod q} (h : On p xs ys) (hx : x ∈ xs) :
    decode q p (code p x) = x.val := by
  by_cases hn : x = 0
  · simp [hn,code,OddLabels.decode]
  have hi := List.idxOf_lt_length_of_mem (h.member hx hn)
  have ht (n : ℕ) (h₁ : n = 1 ∨ n = 2) :
      (2*p.idxOf (mag x) + n - 1)/2 = p.idxOf (mag x) := by omega
  have hr := residues hn
  rw [code, ite_eq_right hn]
  split
  · simp only [OddLabels.decode, ite_eq_right (by omega : 2*p.idxOf (mag x) + 1 ≠ 0),
      ht _ (Or.inl rfl),List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some, List.getElem_idxOf hi]
    split <;> omega
  simp only [OddLabels.decode, ite_eq_right (by omega : 2*p.idxOf (mag x) + 2 ≠ 0),
    ht _ (Or.inr rfl), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some, List.getElem_idxOf hi]
  split <;> omega

end ConductorDescent.Census24.OddLabels
