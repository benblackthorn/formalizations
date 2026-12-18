module

public import ConductorDescent.Applications.PlaneTwins
import ConductorDescent.Applications.PlaneScan
import ConductorDescent.Applications.PlaneRead

/-!
# Reading a packed assignment of residues

All four pairs can be represented by decimal digits at once.
A position missing from a row has zero imbalance, so the same
formula works on the whole signed list.
-/

public section

namespace ConductorDescent.Plane

open SharpData

/-- Row r's given sign function. -/
@[expose]
def sign (f g : Fin 25 → Fin 5) (r : ℕ) (d : Fin 25) : ZMod 5 := row f g r d

/-- The sign data are recorded away from the marked position.
The remaining entry follows from the row sum. -/
structure Assignment (u v : Fin 5 → Fin 25) (x : ℕ → ℕ) (t : ℕ)
    (f g : Fin 25 → Fin 5) (s : ℕ) : Prop extends Allocation u v x t where
  smallSign : s < 10000
  raw : ∀ r < 2, ∀ i < 9, i ≠ 0 →
    signValue t r i (digit s (column i)) = (sign f g r (point x i)).val
  absent : ∀ r < 2, ∀ d, d ∉ support (row u v r) → sign f g r d = 0
  sum : ∀ r < 2, ∑ d ∈ support (row u v r), sign f g r d = 0

variable {u v : Fin 5 → Fin 25} {f g : Fin 25 → Fin 5}
    {x : ℕ → ℕ} {t s r i : ℕ}

private theorem read_entry (h : Allocation u v x t) (f g : Fin 25 → Fin 5)
    (hr : r < 2) (hi : i < 9) (hz : i ≠ 0) :
    entry f g (location (place r i)) (point x (1 + column i)) = row f g r (point x i) := by
  by_cases h₀ : i ≤ 4
  · rw [place, ite_eq_left h₀, show 1 + column i = i by unfold column; omega]
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> rfl
  rw [show point x i = -point x (1 + column i) by
    simpa only [show 5 + column i = i by unfold column; omega] using
      h.opposite (column i) column_bound,
    place, ite_eq_right h₀]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> rfl

private theorem sum_signs {W : Fin 5 → Fin 25} {F : Fin 25 → Fin 5}
    (h : (5 : ℤ) ∣ ∑ i ∈ support W, ((F i).val : ℤ)) :
    ∑ i ∈ support W, (F i : ZMod 5) = 0 := by
  have ht := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr h
  rw [Int.cast_sum] at ht
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_natCast]
  exact (ZMod.natCast_zmod_val (n := 5) (F i : ZMod 5)).symm

theorem assignment (h : Allocation u v x t) (hp : Parity u v f g) :
    ∃ s, Assignment u v x t f g s := by
  have hb (j : ℕ) : ∃ k < 10, j < 4 → ∀ p < 4, 0 < multiplicity (digit t j) p →
      (entry f g (location p) (point x (1 + j))).val =
        if firstLoc (digit t j) = p ∨ k < 5 then k % 5 else (5 - k % 5) % 5 := by
    by_cases hj : j < 4
    · obtain ⟨k, hk, he⟩ := class_signs h hp hj
      exact ⟨k, hk, fun _ => he⟩
    exact ⟨0, by decide, fun he => (hj he).elim⟩
  choose K hl he using hb
  obtain ⟨hs, hd⟩ := packing (f := K) (fun j _ => hl j)
  have h₀ (r : ℕ) (hr : r < 2) (d : Fin 25) (hz : d ∉ support (row u v r)) :
      sign f g r d = 0 := by
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact hp.1 d hz
    exact hp.2.1 d hz
  refine ⟨_, h, hs, fun r hr i hi hz => ?_, h₀, fun r hr => ?_⟩
  · rw [signValue, hd _ column_bound]
    by_cases hn : number t r i = 0
    · rw [ite_eq_left hn, h₀ _ hr _ (by rw [← h.hit hr hi, hn]; omega)]
      rfl
    have hl : place r i < 4 := by unfold place; split <;> omega
    have hm := Nat.pos_of_ne_zero hn
    rw [number, ite_eq_right hz] at hm
    have ht := he (column i) column_bound _ hl hm
    rw [read_entry h f g hr hi hz] at ht
    rw [ite_eq_right hn]
    exact ht.symm
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · exact sum_signs (F := f) (W := u) hp.2.2.1
  exact sum_signs (F := g) (W := v) hp.2.2.2.1

end ConductorDescent.Plane
