module

public import ConductorDescent.Applications.PentagonTotals
import ConductorDescent.Applications.PentagonCells

/-!
# Admissibility of all rows in a bank

At the coprime multipliers compare the projected counts of
the two children, with the required change of halves at the
last stage. The same check applies at every row position.
-/

public section

namespace ConductorDescent.Pentagon.Check

open Binary Grid OddCatalog Nineteen.SignedKeys


namespace Sheet

variable (b : Sheet) (s : Stage)

/-- Sum the counts with prescribed reduction modulo five. -/
@[expose]
def projected (j d : ℕ) (v : Bool) :=
  totalColumns (fun a =>
    let u := s.position j (5*a+d)
    if v then b.upper s u else b.lower u) s.q

/-- Check one direction of the projected half-turn. -/
@[expose]
def pairTest (j d : ℕ) (v : Bool) :=
  agrees (b.projected s j d v) (b.projected s j ((5-d)%5) (v ^^ (s.k == 4))) 12

/-- Conditional test for the projected half-turn. -/
@[expose]
def turning :=
  if s.turn then requireAll (fun j =>
    requireAll (fun d => b.pairTest s j d false &&& b.pairTest s j d true) 5) s.k
  else space

/-- All the admissibility conditions together. -/
@[expose]
def allowed := (b.found s &&& b.room s) &&& b.sizes s &&& b.turning s &&& b.oriented s

variable {b : Sheet} {s : Stage} {i j d : ℕ}

theorem Fits.read_projected (h : Fits b s i) (hq : s.q ≤ 100)
    (hj : j < s.k) (hd : d < 5) (v : Bool) :
    value (b.projected s j d v) 12 i = s.projection (b.code s i) j d v := by
  rw [projected, read_total h.small (by omega), Stage.projection, total_eq, total_eq]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ht : 5*a+d < s.alphabet := by
    rw [Stage.alphabet]
    have := Finset.mem_range.mp ha
    omega
  cases v
  · exact read_lower _ _ (Stage.position_lt hj ht)
  exact h.read_upper (Stage.position_lt hj ht)

theorem Fits.read_turn (h : Fits b s i) (hq : s.q ≤ 100)
    (hv : (b.turning s).testBit i = true) (ht : s.turn = true)
    (hj : j < s.k) (hd : d < 5) (v : Bool) :
    s.projection (b.code s i) j d v =
    s.projection (b.code s i) j ((5-d)%5) (v ^^ (s.k == 4)) := by
  rw [turning, ite_eq_left ht, require_bit h.small] at hv
  have hh := (require_bit h.small _ _).mp (hv j hj) d hd
  rw [Nat.testBit_and, Bool.and_eq_true] at hh
  have he : (b.pairTest s j d v).testBit i = true := by
    cases v
    · exact hh.1
    exact hh.2
  rwa [pairTest, agrees_bit h.small, h.read_projected hq hj hd,
    h.read_projected hq hj (Nat.mod_lt _ (by decide))] at he

theorem permitted (hi : i < width) (hq : s.q ≤ 100) (ha : (b.allowed s).testBit i = true) :
    Fits b s i ∧ s.Admits (b.code s i) := by
  simp only [allowed, Nat.testBit_and, Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨hf, hr⟩, hs⟩, ht⟩, ho⟩ := ha
  have hh : Fits b s i := ⟨hi, hf, hr⟩
  exact ⟨hh, read_lt _ _ _, listed hi hf, fun _ hj => hh.within hj, size_ok hi hq hs,
    fun hp _ hj _ hd v => hh.read_turn hq ht hp hj hd v, hh.order ho⟩

end Sheet

end ConductorDescent.Pentagon.Check
