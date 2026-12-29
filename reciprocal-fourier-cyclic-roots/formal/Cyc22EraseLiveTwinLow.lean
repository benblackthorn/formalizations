module

public import Cyc22EraseLiveTernMirror

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
open scoped BigOperators Classical
open Split (paired)
open Tern (OnRow over_compl vanish_pair some_short)

/-- Ordered pair of keys for the twin case. -/
structure Two where
  /-- First member of an ordered twin pair. -/
  a : Key
  /-- Second member of an ordered twin pair. -/
  b : Key

/-- Underlying key set of the twin pair. -/
@[expose] def Two.keys (P : Two) : Finset Key := {P.a,P.b}

/-- Monic quadratic with the two paired keys as roots. -/
@[expose] def Two.poly (P : Two) (x : Key) := (x-P.a)*(x-P.b)

theorem Two.root (P : Two) {x : Key} (hx : x ∈ P.keys) : P.poly x = 0 := by
  simp only [keys,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> simp [poly]

variable {X : Finset G} {s t : Key → Key} {P : Two}

theorem scaled_moment (P : Two) (u : Key) (j : ℕ) (lt : j < 9) :
    mu (fun x => u*P.poly x) j = if j=8 then -u else 0 := by
  have shape : (fun x => u*P.poly x) =
      (fun x => u*x^2 + (-(u*(P.a+P.b)))*x + u*P.a*P.b) := by
    funext x
    unfold Two.poly
    ring
  have j10 : j < 10 := Nat.lt_succ_of_lt lt
  rw [shape,square_sum _ _ _ j (Nat.lt_succ_of_lt j10),ite_eq_right (Nat.succ_lt_succ lt).ne,
      ite_eq_right j10.ne]
  by_cases e : j=8
  · simp [e]
  · rw [ite_eq_right (fun h : j+2 = 10 => e (Nat.succ.inj (Nat.succ.inj h))),ite_eq_right e]
    ring

theorem lower_digit (cx : X.card = 11) (count : (Split.paired X).card = 2)
    (atP : Split.paired X = P.keys) (hit : OnRow X s t) (lo : Low 4 t) (drop : mu t 7 = 0) :
    ∃ k : Key, k ≠ 0 ∧ ∀ x, t x = k * P.poly x := by
  let k := -mu t 8
  let v := fun x => k*P.poly x
  have card := over_compl _ 2 count
  have eqn (j : ℕ) (lt : j < 9) : mu t j = mu v j := by
    dsimp only [v]
    rw [scaled_moment P k j lt]
    have cut : ∀ i : Fin 9, i.val < 7 ∨ i.val = 7 ∨ i.val = 8 := by decide
    rcases (show j < 7 ∨ j=7 ∨ j=8 from cut ⟨j,lt⟩) with small|rfl|rfl
    · rw [lo j (Nat.add_lt_add_right small 4), ite_eq_right (Nat.lt_succ_of_lt small).ne]
    · simpa using drop
    · simp [k]
  have zero : ∀ x, t x - v x = 0 := by
    refine zero_moments 9 (Split.paired X)ᶜ (fun x => t x-v x)
      (Nat.succ.inj (Nat.succ.inj card)) ?_ ?_
    · intro x off
      have p : x ∈ Split.paired X := by
        erw [Finset.mem_compl] at off
        exact not_not.mp off
      rw [atP] at p
      simp only [v,vanish_pair hit x off, P.root p, mul_zero, sub_zero]
    · intro j lt
      simp only [mu,sub_mul,Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (eqn j lt)
  refine ⟨k,?_,fun x => sub_eq_zero.mp (zero x)⟩
  obtain ⟨x,nz⟩ := some_short cx (by rw [count]; decide) hit
  intro bad
  apply nz
  rw [sub_eq_zero.mp (zero x)]
  exact (congrArg (· * P.poly x) bad).trans (zero_mul _)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour.Twin
end
