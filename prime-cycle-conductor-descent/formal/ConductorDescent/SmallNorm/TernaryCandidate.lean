module

public import ConductorDescent.SmallNorm.TernarySettings
public import ConductorDescent.SmallNorm.TernaryWalk

/-!
# A normalized reading with exact phases

The reading determines the template and the order of its eleven
occurrences. A separate choice from its short list of settings
restores all actual fifth-root exponents. The phase representatives
are retained, including those of any exterior cosets.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary

open Boundary

universe u

variable {G : Type u} [Group G] {A : G → ℂ} {k : ℕ}

/-- Symbol at a template occurrence after applying the chosen fifth-root setting. -/
@[expose]
def valueAt (n k i : ℕ) := tuned n k ((template n)[i]?.getD 0)

theorem tuned_class (n k x : ℕ) : tuned n k x / 15 = x / 15 := by
  unfold tuned
  omega

theorem tuned_tone (n k x : ℕ) :
    tone (tuned n k x) = face (faceIndex n k (x / 15)) (tone x) :=
  tone_mk (Fin.isLt _) (Nat.mod_lt _ (by decide))

theorem tuned_cube (n k x : ℕ) : tuned n k x % 3 = x % 3 := by
  unfold tuned
  omega

theorem valueAt_class (n k : ℕ) (i : Fin 11) : valueAt n k i.val / 15 = label n i / 15 :=
  tuned_class _ _ _

/-- An anchored ordering of a template with phases that recover the given row. -/
structure Candidate (A : G → ℂ) where
  /-- Index from 0 to 59 of the normalized inventory template. -/
  n : ℕ
  small : n < 60
  /-- Permutation assigning template occurrences to positions in the reading order. -/
  p : Equiv.Perm (Fin 11)
  zero : p 0 = 0
  one : p 1 = 1
  first : First n p
  /-- Listed setting that recovers the actual fifth-root exponents. -/
  ticket : ℕ
  listed : ticket ∈ settings n
  /-- Group element at the time origin of the anchored reading. -/
  x : G
  /-- Clock identifying the eleven time indices with the group. -/
  e : Fin 11 ≃ G
  clock : Clock e
  /-- Primitive fifth root used to recover the row symbols. -/
  z : ℂ
  /-- Primitive cube root used to recover the row symbols. -/
  w : ℂ
  /-- Phase representatives for the occupied cosets of the fifteenth roots. -/
  H : ℕ → ℂ
  fifth : IsPrimitiveRoot z 5
  third : IsPrimitiveRoot w 3
  distinct : Distinct (template n) H
  letter : ∀ i, fromSite e x A (reading i) =
    symbol z w H (valueAt n ticket (p i).val)

theorem candidate [Fintype G] (hk : k ≠ 0) (size : Fintype.card G = 11)
    (h : Projected k (rowBag A)) : Nonempty (Candidate A) := by
  obtain ⟨n, hn, f⟩ := h.normalized hk
  obtain ⟨p, pos⟩ := position size hn f
  obtain ⟨q, pos, fst⟩ := first_position hn pos
  obtain ⟨x, e, z, w, H, J, c, hz, hw, d, eq⟩ := pos.frame
  obtain ⟨y, K, W, hy, dk, a, b, values⟩ := reframe hz J (lead n) w d
  obtain ⟨i, mem, exacts⟩ := setting hn W a b
  refine ⟨⟨n, hn, q, pos.zero, pos.one, fst, i, mem, x, e, c, y, w, K, hy, hw, dk, ?_⟩⟩
  intro j
  rw [eq, values]
  change _ = symbol y w K (tuned n i (label n (q j)))
  unfold tuned
  rw [exacts _ (label_mem hn _), symbol_at _ _ _ _ _ _ (Fin.isLt _) (Nat.mod_lt _ (by decide))]
  rfl

/-- Occurrence number in the ordinary increasing order of time. -/
@[expose]
def atTime (p : Equiv.Perm (Fin 11)) (i : Fin 11) := p (reading.symm i)

theorem Candidate.at_time (c : Candidate A) (i : Fin 11) :
    fromSite c.e c.x A i = symbol c.z c.w c.H (valueAt c.n c.ticket (atTime c.p i).val) := by
  simpa only [atTime, Equiv.apply_symm_apply] using c.letter (reading.symm i)

/-- A conclusion verified on every surviving reading of the template. -/
theorem Candidate.checked (c : Candidate A) (f : Check) (ok : run c.n f (initials c.n) = true) :
    f (c.p 2).val (c.p 3).val (c.p 4).val (c.p 5).val (c.p 6).val
      (c.p 7).val (c.p 8).val (c.p 9).val (c.p 10).val = true :=
  run_applies c.small c.first c.zero c.one ok

end ConductorDescent.SmallNorm.Time.Eleven.Ternary
