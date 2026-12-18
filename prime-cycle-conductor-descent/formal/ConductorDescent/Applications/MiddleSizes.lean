module

public import ConductorDescent.Applications.BandSpectrum
public import ConductorDescent.Applications.SoloCounts

/-!
# Sizes of the two selected levels

An attained proper level has size zero or four modulo
five. At most one of the two can contain the height zero.
In a selected class of at most ten or exactly fifteen
sites, one of the two sizes must therefore be five.
-/

public section

namespace ConductorDescent.MiddleMasks

open Motion Crossings HeightFactors

open DigitCheck

/-- Select a single height in the time ordering. -/
@[expose]
def atHeight (U : Heights) (p : ℤ) (i : ℕ) : Bool := decide (U (time i) = p)

/-- The selected positions are exactly two levels. -/
@[expose]
def Pair (M : ℕ → Bool) (U : Heights) (p d : ℤ) : Prop :=
  ∀ i < 29, M i = true ↔ U (time i) = p ∨ U (time i) = d

variable {M : ℕ → Bool} {U : Heights} {p d : ℤ}

private theorem number (U : Heights) (p : ℤ) :
    Solo.count (atHeight U p) 29 = (sites U p).card := by
  rw [Solo.count_sum, sites, Finset.card_filter]
  have hh := time_sum (fun i => if U i = p then (1 : ℕ) else 0)
  rw [← Multiplicative.ofAdd.sum_comp] at hh
  apply Eq.trans _ hh
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : U (time i) = p <;> simp [atHeight, he]

private theorem nonzero (hc : RowCounts U) (hp : p ≠ 0) : 5 ∣ (sites U p).card := by
  have he := hc (fun x => if x = p then 1 else 0) (ite_eq_right (Ne.symm hp))
  rw [← Multiplicative.ofAdd.sum_comp] at he
  simpa only [sites, Int.emod_zero, Finset.card_filter] using he

private theorem length (h : Pair M U p d) (hd : p ≠ d) :
    Solo.count M 29 = (sites U p).card + (sites U d).card := by
  rw [← number, ← number, Solo.count_sum, Solo.count_sum, Solo.count_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he := h i (Finset.mem_range.mp hi)
  by_cases hp : U (time i) = p
  · simp [he.mpr (.inl hp), atHeight, hp, hd]
  by_cases hx : U (time i) = d
  · simp [he.mpr (.inr hx), atHeight, hx, Ne.symm hd]
  have hm : M i ≠ true := fun hu => (he.mp hu).elim hp hx
  simp [Bool.eq_false_iff.mpr hm, atHeight, hp, hx]

theorem Pair.sizes (h : Pair M U p d) (hc : RowCounts U)
    (hp : ∃ i, U i = p) (hd : ∃ i, U i = d) (hn : p ≠ d)
    (hk : Solo.count M 29 ≤ 10 ∨ Solo.count M 29 = 15) :
    5 < Solo.count M 29 ∧
    (Solo.count (atHeight U p) 29 = 5 ∨
      Solo.count M 29 ≠ 10 ∧ Solo.count (atHeight U p) 29 = Solo.count M 29 - 5) := by
  have h₁ := proper hc hp hd hn
  have h₂ := proper hc hd hp hn.symm
  have h₃ : 5 ∣ (sites U p).card ∨ 5 ∣ (sites U d).card := by
    by_cases he : p = 0
    · exact .inr (nonzero hc (by omega))
    exact .inl (nonzero hc he)
  unfold BlockSize at h₁ h₂
  rw [length h hn] at hk
  rw [length h hn, number]
  omega

end ConductorDescent.MiddleMasks
